(* Written by proofs/layout.py from sandbox/system/capdl/agent.py. Do not edit it. *)

theory Agentic_Agent_Layout
  imports Agentic_Layout
begin

text \<open>What each slot holds in the image that runs an agent, on the Raspberry Pi 4.\<close>

definition agent_layout :: layout where
  "agent_layout = \<lparr>
    domains = 10,
    monitor_bits = 10,
    monitor_holds =
    [(1, The_Monitor, []),
     (2, Its_CNode, []),
     (3, Endpoint_number 0, [Receive]),
     (4, Thread_of 0, []),
     (5, Space_of 0, []),
     (6, Thread_of 1, []),
     (7, Space_of 1, []),
     (8, CNode_number 1, []),
     (9, Thread_of 2, []),
     (10, Space_of 2, []),
     (11, Thread_of 3, []),
     (12, Space_of 3, []),
     (13, Endpoint_number 1, [Send, Grant_Reply]),
     (14, Notification_number 0, [Send]),
     (15, Thread_of 4, []),
     (16, Space_of 4, []),
     (17, Endpoint_number 2, [Send, Grant_Reply]),
     (18, Notification_number 1, [Send]),
     (19, Thread_of 5, []),
     (20, Space_of 5, []),
     (21, Endpoint_number 3, [Send, Grant_Reply]),
     (22, Notification_number 2, [Send]),
     (23, Thread_of 6, []),
     (24, Space_of 6, []),
     (25, Endpoint_number 4, [Send, Grant_Reply]),
     (26, Notification_number 3, [Send]),
     (27, Page_number 0, [Receive, Send]),
     (28, Page_number 1, [Receive, Send]),
     (29, Page_number 2, [Receive, Send]),
     (30, Page_number 3, [Receive, Send]),
     (31, Page_number 4, [Receive, Send]),
     (32, Page_number 5, [Receive, Send]),
     (33, Page_number 5, [Receive, Send]),
     (34, Page_number 6, [Receive, Send]),
     (35, Page_number 7, [Receive, Send]),
     (36, Page_number 7, [Receive, Send]),
     (37, Page_number 8, [Receive, Send]),
     (38, Page_number 8, [Receive, Send]),
     (39, Thread_of 7, []),
     (40, Space_of 7, []),
     (41, Thread_of 9, []),
     (42, Space_of 9, []),
     (43, Thread_of 8, []),
     (44, Space_of 8, [])],
    cnodes =
    [\<lparr>owner = 0, size_bits = 8, holds =
      [(8, Endpoint_number 0, [Send, Grant_Reply]),
       (9, Endpoint_number 5, [Receive]),
       (17, Endpoint_number 6, [Send]),
       (18, Endpoint_number 7, [Send])]\<rparr>,
     \<lparr>owner = 1, size_bits = 8, holds =
      [(2, Endpoint_number 5, [Send, Grant_Reply]),
       (9, Endpoint_number 5, [Send]),
       (10, Endpoint_number 6, [Receive])]\<rparr>,
     \<lparr>owner = 2, size_bits = 8, holds =
      [(2, Endpoint_number 5, [Send, Grant_Reply]),
       (9, Endpoint_number 5, [Send]),
       (10, Endpoint_number 7, [Receive])]\<rparr>,
     \<lparr>owner = 3, size_bits = 8, holds =
      [(0, Endpoint_number 5, [Send, Grant_Reply]),
       (1, Endpoint_number 1, [Receive]),
       (2, CNode_number 4, []),
       (4, Notification_number 4, [Send])]\<rparr>,
     \<lparr>owner = 3, size_bits = 8, holds =
      [(0, CNode_number 4, [])]\<rparr>,
     \<lparr>owner = 4, size_bits = 8, holds =
      [(0, Endpoint_number 5, [Send, Grant_Reply]),
       (1, Endpoint_number 2, [Receive]),
       (2, CNode_number 6, []),
       (4, Notification_number 4, [Send])]\<rparr>,
     \<lparr>owner = 4, size_bits = 8, holds =
      [(0, CNode_number 6, [])]\<rparr>,
     \<lparr>owner = 5, size_bits = 8, holds =
      [(0, Endpoint_number 5, [Send, Grant_Reply]),
       (1, Endpoint_number 3, [Receive]),
       (2, CNode_number 8, []),
       (4, Notification_number 4, [Send])]\<rparr>,
     \<lparr>owner = 5, size_bits = 8, holds =
      [(0, CNode_number 8, [])]\<rparr>,
     \<lparr>owner = 6, size_bits = 8, holds =
      [(0, Endpoint_number 5, [Send, Grant_Reply]),
       (1, Endpoint_number 4, [Receive]),
       (2, CNode_number 10, [])]\<rparr>,
     \<lparr>owner = 6, size_bits = 8, holds =
      [(0, CNode_number 10, [])]\<rparr>,
     \<lparr>owner = 7, size_bits = 8, holds =
      [(2, Endpoint_number 5, [Send, Grant_Reply]),
       (9, Device_of 0, []),
       (10, Notification_number 4, [Receive]),
       (12, Notification_number 0, [Send]),
       (13, Notification_number 1, [Send]),
       (14, Notification_number 2, [Send])]\<rparr>,
     \<lparr>owner = 8, size_bits = 8, holds =
      [(2, Endpoint_number 5, [Send, Grant_Reply]),
       (12, Notification_number 0, [Send]),
       (13, Notification_number 1, [Send]),
       (14, Notification_number 2, [Send]),
       (15, Notification_number 4, [Send])]\<rparr>,
     \<lparr>owner = 9, size_bits = 8, holds =
      [(2, Endpoint_number 5, [Send, Grant_Reply]),
       (10, Notification_number 5, [Receive])]\<rparr>]\<rparr>"

text \<open>What \<open>start.c\<close> tells the monitor that its slots are for.\<close>

definition agent_plan :: "(nat \<times> slot_use) list" where
  "agent_plan =
    [(0, Unused),
     (3, Control),
     (4, Thread),
     (5, AddressSpace),
     (6, Thread),
     (7, AddressSpace),
     (8, DomainCNode 64 8),
     (9, Thread),
     (11, Thread),
     (13, Endpoint),
     (14, Notification),
     (15, Thread),
     (17, Endpoint),
     (18, Notification),
     (19, Thread),
     (21, Endpoint),
     (22, Notification),
     (23, Thread),
     (25, Endpoint),
     (26, Notification),
     (27, Frame),
     (28, Frame),
     (29, Frame),
     (30, Frame),
     (31, Frame),
     (32, Frame),
     (33, Frame),
     (34, Frame),
     (35, Frame),
     (36, Frame),
     (37, Frame),
     (38, Frame),
     (39, Thread),
     (41, Thread),
     (43, Thread),
     (45, Spare),
     (46, Spare),
     (47, Spare),
     (48, Spare),
     (49, Spare),
     (50, Spare),
     (51, Spare),
     (52, Spare)]"

theorem agent_layout_fits: "layout_fits agent_layout agent_plan"
  by code_simp

theorem agent_layout_apart: "layout_apart agent_layout"
  by code_simp

end
