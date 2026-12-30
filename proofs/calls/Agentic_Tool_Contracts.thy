(*
 * What the project relies on in the code of a tool server, in words that need no C.
 *)

theory Agentic_Tool_Contracts
  imports "HOL-Library.Word"
begin

type_synonym message = "8 word list"

section \<open>What the sanitiser lets through\<close>

text \<open>The rules of sandbox/tools/sanitiser/tool.c. Whether they are wise is not proved.\<close>

definition bytes :: "string \<Rightarrow> message" where
  "bytes = map of_char"

definition printable :: "8 word \<Rightarrow> bool" where
  "printable c \<longleftrightarrow> c = 10 \<or> 32 \<le> c \<and> c \<le> 126"

definition upper_or_digit :: "8 word \<Rightarrow> bool" where
  "upper_or_digit c \<longleftrightarrow> 48 \<le> c \<and> c \<le> 57 \<or> 65 \<le> c \<and> c \<le> 90"

definition lower :: "8 word \<Rightarrow> 8 word" where
  "lower c = (if 65 \<le> c \<and> c \<le> 90 then c + 32 else c)"

text \<open>\<open>begins any w t\<close>: the text \<open>t\<close> starts with \<open>w\<close>, in capitals or not if \<open>any\<close>.\<close>

definition begins :: "bool \<Rightarrow> message \<Rightarrow> message \<Rightarrow> bool" where
  "begins any w t \<longleftrightarrow> take (length w) (if any then map lower t else t) = w"

definition aws_key :: "message \<Rightarrow> bool" where
  "aws_key t \<longleftrightarrow> begins False (bytes ''AKIA'') t \<and> 20 \<le> length t \<and> list_all upper_or_digit (take 20 t)"

definition starts_secret :: "message \<Rightarrow> bool" where
  "starts_secret t \<longleftrightarrow> begins False (bytes ''sk-'') t \<or> begins False (bytes ''ghp_'') t \<or>
     begins False (bytes ''gho_'') t \<or> begins False (bytes ''-----BEGIN '') t \<or>
     begins True (bytes ''5ec4e7'') t \<or> aws_key t"

definition text_ok :: "message \<Rightarrow> bool" where
  "text_ok t \<longleftrightarrow> list_all printable t \<and> (\<forall>i < length t. \<not> starts_secret (drop i t))"

text \<open>
  A client sends either one byte as a code, which is not checked, or a text of at most 256 bytes.
  \<open>accepts\<close> is the filter: the sanitiser releases nothing else.
\<close>

definition accepts :: "message \<Rightarrow> bool" where
  "accepts t \<longleftrightarrow> length t = 1 \<or> t \<noteq> [] \<and> length t \<le> 256 \<and> text_ok t"

section \<open>What the sanitiser does with a request\<close>

text \<open>
  \<open>used\<close> counts the messages that it has taken from this client's badge, and \<open>shared\<close> is the text
  that it found in the client's buffer, if it looked. \<open>answer\<close> is \<open>None\<close> if the request was refused.
\<close>

record sanitised =
  answer :: "64 word option"
  released :: "message option"

definition sanitises :: "nat \<Rightarrow> 64 word \<Rightarrow> message option \<Rightarrow> sanitised" where
  "sanitises used request shared = (
     let kind = request mod 256; v = request div 256;
         refuse = \<lparr>answer = None, released = None\<rparr>
     in if kind = 3 then \<lparr>answer = Some (of_nat (8 - used)), released = None\<rparr>
        else if 8 \<le> used then refuse
        else if kind = 1 \<and> v \<le> 255 then \<lparr>answer = Some v, released = Some [ucast v]\<rparr>
        else if kind = 2 then (case shared of
            Some t \<Rightarrow> if t \<noteq> [] \<and> length t = unat v \<and> length t \<le> 256 \<and> text_ok t
              then \<lparr>answer = Some v, released = Some t\<rparr> else refuse
          | None \<Rightarrow> refuse)
        else refuse)"

theorem released_accepted:
  "released (sanitises used request shared) = Some t \<Longrightarrow> accepts t \<and> used < 8"
  by (auto simp: sanitises_def accepts_def Let_def split: if_splits option.splits)


section \<open>What a client of credential-store asks for\<close>

text \<open>
  A request names one of two credentials, or asks how many clients wait. \<open>waiting\<close> is that number, in
  one byte. The data goes to the client's own buffer, and a call that is held gets no answer yet.
\<close>

datatype (plugins only: code) wish = Give message | Hold | Refuse

definition wishes :: "64 word \<Rightarrow> 8 word \<Rightarrow> (nat \<Rightarrow> message) \<Rightarrow> wish" where
  "wishes request waiting secret = (
     let kind = request mod 256; which = request div 256 in
     if kind = 1 \<and> which < 2 then Give (secret (unat which))
     else if kind = 2 \<and> which < 2 then Hold
     else if kind = 3 then Give [waiting]
     else Refuse)"

end
