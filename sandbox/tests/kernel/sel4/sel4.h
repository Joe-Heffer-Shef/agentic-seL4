/*
 * The part of seL4's interface that the monitor uses, for host tests. fake_kernel.c
 * implements it. Names, argument order and error numbers are seL4's, from the sources
 * that sel4/tutorials-manifest.xml pins.
 */

#ifndef SEL4_H
#define SEL4_H

#include <stdint.h>

typedef uint64_t seL4_Word;
typedef seL4_Word seL4_CPtr;
typedef uint8_t seL4_Uint8;
typedef uint32_t seL4_Uint32;

typedef enum {
    seL4_NoError,
    seL4_InvalidArgument,
    seL4_InvalidCapability,
    seL4_IllegalOperation,
    seL4_RangeError,
    seL4_AlignmentError,
    seL4_FailedLookup,
    seL4_TruncatedMessage,
    seL4_DeleteFirst,
} seL4_Error;

/* In seL4 the bits are write, read, grant and grant-reply, from the lowest up. */
typedef struct {
    seL4_Word words[1];
} seL4_CapRights_t;

typedef struct {
    seL4_Word rip; /* `pc` on AArch64: the first register on both */
} seL4_UserContext;

enum {
    seL4_CapNull = 0,
    seL4_CapInitThreadTCB = 1,
    seL4_CapInitThreadCNode = 2,
};

#define seL4_WordBits 64
#define seL4_PageBits 12
#define seL4_MaxPrio 255
#define seL4_X86_Default_VMAttributes 0
#define seL4_ARM_Default_VMAttributes 3
#define seL4_ARM_ExecuteNever 4

static inline seL4_CapRights_t seL4_CapRights_new(seL4_Word grant_reply, seL4_Word grant,
                                                  seL4_Word read, seL4_Word write)
{
    seL4_CapRights_t rights = {{grant_reply << 3 | grant << 2 | read << 1 | write}};
    return rights;
}
#define seL4_CanRead seL4_CapRights_new(0, 0, 1, 0)
#define seL4_CanWrite seL4_CapRights_new(0, 0, 0, 1)
#define seL4_ReadWrite seL4_CapRights_new(0, 0, 1, 1)
#define seL4_NoRights seL4_CapRights_new(0, 0, 0, 0)

seL4_Error seL4_CNode_Copy(seL4_CPtr root, seL4_Word index, seL4_Uint8 depth, seL4_CPtr from_root,
                           seL4_Word from_index, seL4_Uint8 from_depth, seL4_CapRights_t rights);
seL4_Error seL4_CNode_Mint(seL4_CPtr root, seL4_Word index, seL4_Uint8 depth, seL4_CPtr from_root,
                           seL4_Word from_index, seL4_Uint8 from_depth, seL4_CapRights_t rights,
                           seL4_Word badge);
seL4_Error seL4_CNode_Revoke(seL4_CPtr root, seL4_Word index, seL4_Uint8 depth);
seL4_Error seL4_CNode_Delete(seL4_CPtr root, seL4_Word index, seL4_Uint8 depth);
seL4_Error seL4_TCB_Suspend(seL4_CPtr tcb);
seL4_Error seL4_TCB_Resume(seL4_CPtr tcb);
seL4_Error seL4_TCB_SetPriority(seL4_CPtr tcb, seL4_CPtr authority, seL4_Word priority);
seL4_Error seL4_TCB_ReadRegisters(seL4_CPtr tcb, int suspend, seL4_Uint8 flags, seL4_Word count,
                                  seL4_UserContext *regs);
seL4_Error seL4_X86_Page_Map(seL4_CPtr frame, seL4_CPtr vspace, seL4_Word vaddr,
                             seL4_CapRights_t rights, seL4_Word attributes);
seL4_Error seL4_X86_Page_Unmap(seL4_CPtr frame);
seL4_Error seL4_ARM_Page_Map(seL4_CPtr frame, seL4_CPtr vspace, seL4_Word vaddr,
                             seL4_CapRights_t rights, seL4_Word attributes);
seL4_Error seL4_ARM_Page_Unmap(seL4_CPtr frame);

/* For serve.c, in fake_messages.c. */
typedef struct {
    seL4_Word words[1];
} seL4_MessageInfo_t;

static inline seL4_MessageInfo_t seL4_MessageInfo_new(seL4_Word label, seL4_Word caps_unwrapped,
                                                      seL4_Word extra_caps, seL4_Word length)
{
    seL4_MessageInfo_t info = {{label << 12 | caps_unwrapped << 9 | extra_caps << 7 | length}};
    return info;
}
static inline seL4_Word seL4_MessageInfo_get_label(seL4_MessageInfo_t info)
{
    return info.words[0] >> 12;
}
static inline seL4_Word seL4_MessageInfo_get_length(seL4_MessageInfo_t info)
{
    return info.words[0] & 0x7f;
}
seL4_Word seL4_GetMR(int i);
void seL4_SetMR(int i, seL4_Word mr);
seL4_MessageInfo_t seL4_Recv(seL4_CPtr src, seL4_Word *sender);
seL4_MessageInfo_t seL4_ReplyRecv(seL4_CPtr src, seL4_MessageInfo_t info, seL4_Word *sender);
void seL4_Signal(seL4_CPtr notification);
void seL4_Yield(void);

#endif /* SEL4_H */
