/*
 * The functions of seL4's library (libsel4) that the monitor uses to enter the kernel.
 *
 * proofs/libsel4.py wrote this file. Do not edit it.
 * It is libsel4 at commit 6afa59fbcddffdb7029ab5559c10a0cad5caaa74,
 * for AARCH64_bcm2711_verified.cmake, after the C preprocessor.
 *
 * Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
 * SPDX-License-Identifier: BSD-2-Clause
 *
 * Changes:
 *   - Attributes and __thread are left out. __sel4_ipc_buffer is called sel4_ipc_buffer.
 *   - An enum that seL4 pads to the size of a long has the type unsigned long.
 *   - "asm volatile("svc #0" ...)" is a call to enter_kernel, with what the code put into
 *     the registers x7 and x0 to x5. The variables that the assembly gives a value get it from
 *     returned_register. any_register stands for a register that the code does not set.
 */

/* Proofs only: the instruction that enters the kernel, and the registers around it. */
void enter_kernel(unsigned long x7, unsigned long x0, unsigned long x1, unsigned long x2, unsigned long x3, unsigned long x4, unsigned long x5);
unsigned long any_register(void);
unsigned long returned_register(void);

typedef signed char seL4_Int8;

typedef unsigned char seL4_Uint8;

typedef unsigned long int seL4_Uint64;

typedef seL4_Int8 seL4_Bool;

typedef seL4_Uint64 seL4_Word;

typedef seL4_Word seL4_CPtr;

typedef struct seL4_UserContext_ {
    seL4_Word pc, sp, spsr, x0, x1, x2, x3, x4, x5, x6, x7, x8, x16, x17, x18, x29, x30;
    seL4_Word x9, x10, x11, x12, x13, x14, x15, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28;
    seL4_Word tpidr_el0, tpidrro_el0;
} seL4_UserContext;

typedef seL4_CPtr seL4_ARM_Page;

enum {
    seL4_ARM_PageCacheable = 0x01,
    seL4_ARM_ParityEnabled = 0x02,
    seL4_ARM_Default_VMAttributes = 0x03,
    seL4_ARM_ExecuteNever = 0x04
};
typedef unsigned long seL4_ARM_VMAttributes;

enum {
       seL4_SysCall = -1,
       seL4_SysReplyRecv = -2,
       seL4_SysSend = -3,
       seL4_SysNBSend = -4,
       seL4_SysRecv = -5,
       seL4_SysReply = -6,
       seL4_SysYield = -7,
       seL4_SysNBRecv = -8
};
typedef unsigned long seL4_Syscall_ID;

typedef enum {
    seL4_NoError = 0,
    seL4_InvalidArgument,
    seL4_InvalidCapability,
    seL4_IllegalOperation,
    seL4_RangeError,
    seL4_AlignmentError,
    seL4_FailedLookup,
    seL4_TruncatedMessage,
    seL4_DeleteFirst,
    seL4_RevokeFirst,
    seL4_NotEnoughMemory,
    seL4_NumErrors
} seL4_Error;

enum seL4_MsgLimits {
    seL4_MsgLengthBits = 7,
    seL4_MsgExtraCapBits = 2,
    seL4_MsgMaxLength = 120
};

struct seL4_CapRights {
    seL4_Uint64 words[1];
};

typedef struct seL4_CapRights seL4_CapRights_t;

struct seL4_MessageInfo {
    seL4_Uint64 words[1];
};

typedef struct seL4_MessageInfo seL4_MessageInfo_t;

static inline seL4_MessageInfo_t
seL4_MessageInfo_new(seL4_Uint64 label, seL4_Uint64 capsUnwrapped, seL4_Uint64 extraCaps, seL4_Uint64 length) {
    seL4_MessageInfo_t seL4_MessageInfo;
    ((void)(0));
    ((void)(0));
    ((void)(0));
    ((void)(0));
    seL4_MessageInfo.words[0] = 0
        | (label & 0xfffffffffffffull) << 12
        | (capsUnwrapped & 0x7ull) << 9
        | (extraCaps & 0x3ull) << 7
        | (length & 0x7full) << 0;
    return seL4_MessageInfo;
}

static inline seL4_Uint64
seL4_MessageInfo_get_label(seL4_MessageInfo_t seL4_MessageInfo) {
    seL4_Uint64 ret;
    ret = (seL4_MessageInfo.words[0] & 0xfffffffffffff000ull) >> 12;
    if (__builtin_expect(!!(0 && (ret & (1ull << (63)))), 0)) {
        ret |= 0x0;
    }
    return ret;
}

static inline seL4_Uint64
seL4_MessageInfo_get_length(seL4_MessageInfo_t seL4_MessageInfo) {
    seL4_Uint64 ret;
    ret = (seL4_MessageInfo.words[0] & 0x7full) >> 0;
    if (__builtin_expect(!!(0 && (ret & (1ull << (63)))), 0)) {
        ret |= 0x0;
    }
    return ret;
}

typedef struct seL4_IPCBuffer_ {
    seL4_MessageInfo_t tag;
    seL4_Word msg[seL4_MsgMaxLength];
    seL4_Word userData;
    seL4_Word caps_or_badges[((1ul<<(seL4_MsgExtraCapBits))-1)];
    seL4_CPtr receiveCNode;
    seL4_CPtr receiveIndex;
    seL4_Word receiveDepth;
} seL4_IPCBuffer;

typedef seL4_CPtr seL4_CNode;

typedef seL4_CPtr seL4_TCB;

extern seL4_IPCBuffer *sel4_ipc_buffer;

static inline void seL4_SetIPCBuffer(seL4_IPCBuffer *ipc_buffer)
{
    sel4_ipc_buffer = ipc_buffer;
    return;
}

static inline seL4_IPCBuffer *seL4_GetIPCBuffer(void)
{
    return sel4_ipc_buffer;
}

static inline seL4_Word seL4_GetMR(int i)
{
    return seL4_GetIPCBuffer()->msg[i];
}

static inline void seL4_SetMR(int i, seL4_Word mr)
{
    seL4_GetIPCBuffer()->msg[i] = mr;
}

static inline void seL4_SetCap(int i, seL4_CPtr cptr)
{
    seL4_GetIPCBuffer()->caps_or_badges[i] = (seL4_Word)cptr;
}

static inline void arm_sys_send_null(seL4_Word sys, seL4_Word src, seL4_Word info_arg)
{
    seL4_Word destptr = src;
    seL4_Word info = info_arg;
    seL4_Word scno = sys;
    seL4_Word unset2 = any_register();
    seL4_Word unset3 = any_register();
    seL4_Word unset4 = any_register();
    seL4_Word unset5 = any_register();
    enter_kernel(scno, destptr, info, unset2, unset3, unset4, unset5);
    destptr = returned_register();
    info = returned_register();
}

static inline void arm_sys_recv(seL4_Word sys, seL4_Word src, seL4_Word *out_badge, seL4_Word *out_info,
                                seL4_Word *out_mr0, seL4_Word *out_mr1, seL4_Word *out_mr2, seL4_Word *out_mr3, seL4_Word reply)
{
    seL4_Word src_and_badge = src;
    seL4_Word info;
    seL4_Word msg0;
    seL4_Word msg1;
    seL4_Word msg2;
    seL4_Word msg3;
    ;
    seL4_Word scno = sys;
    seL4_Word unset1 = any_register();
    seL4_Word unset2 = any_register();
    seL4_Word unset3 = any_register();
    seL4_Word unset4 = any_register();
    seL4_Word unset5 = any_register();
    enter_kernel(scno, src_and_badge, unset1, unset2, unset3, unset4, unset5);
    msg0 = returned_register();
    msg1 = returned_register();
    msg2 = returned_register();
    msg3 = returned_register();
    info = returned_register();
    src_and_badge = returned_register();
    *out_badge = src_and_badge;
    *out_info = info;
    *out_mr0 = msg0;
    *out_mr1 = msg1;
    *out_mr2 = msg2;
    *out_mr3 = msg3;
}

static inline void arm_sys_send_recv(seL4_Word sys, seL4_Word dest, seL4_Word *out_badge, seL4_Word info_arg,
                                     seL4_Word *out_info, seL4_Word *in_out_mr0, seL4_Word *in_out_mr1, seL4_Word *in_out_mr2, seL4_Word *in_out_mr3, seL4_Word reply)
{
    seL4_Word destptr = dest;
    seL4_Word info = info_arg;
    seL4_Word msg0 = *in_out_mr0;
    seL4_Word msg1 = *in_out_mr1;
    seL4_Word msg2 = *in_out_mr2;
    seL4_Word msg3 = *in_out_mr3;
    ;
    seL4_Word scno = sys;
    enter_kernel(scno, destptr, info, msg0, msg1, msg2, msg3);
    msg0 = returned_register();
    msg1 = returned_register();
    msg2 = returned_register();
    msg3 = returned_register();
    info = returned_register();
    destptr = returned_register();
    *out_info = info;
    *out_badge = destptr;
    *in_out_mr0 = msg0;
    *in_out_mr1 = msg1;
    *in_out_mr2 = msg2;
    *in_out_mr3 = msg3;
}

static inline void arm_sys_null(seL4_Word sys)
{
    seL4_Word scno = sys;
    seL4_Word unset0 = any_register();
    seL4_Word unset1 = any_register();
    seL4_Word unset2 = any_register();
    seL4_Word unset3 = any_register();
    seL4_Word unset4 = any_register();
    seL4_Word unset5 = any_register();
    enter_kernel(scno, unset0, unset1, unset2, unset3, unset4, unset5);
}

static inline void seL4_Signal(seL4_CPtr dest)
{
    arm_sys_send_null(seL4_SysSend, dest, seL4_MessageInfo_new(0, 0, 0, 0).words[0]);
}

static inline seL4_MessageInfo_t seL4_Recv(seL4_CPtr src, seL4_Word *sender)
{
    seL4_MessageInfo_t info;
    seL4_Word badge;
    seL4_Word msg0;
    seL4_Word msg1;
    seL4_Word msg2;
    seL4_Word msg3;
    arm_sys_recv(seL4_SysRecv, src, &badge, &info.words[0], &msg0, &msg1, &msg2, &msg3, 0);
    seL4_SetMR(0, msg0);
    seL4_SetMR(1, msg1);
    seL4_SetMR(2, msg2);
    seL4_SetMR(3, msg3);
    if (sender) {
        *sender = badge;
    }
    return info;
}

static inline seL4_MessageInfo_t seL4_CallWithMRs(seL4_CPtr dest, seL4_MessageInfo_t msgInfo,
                                                        seL4_Word *mr0, seL4_Word *mr1, seL4_Word *mr2, seL4_Word *mr3)
{
    seL4_MessageInfo_t info;
    seL4_Word msg0 = 0;
    seL4_Word msg1 = 0;
    seL4_Word msg2 = 0;
    seL4_Word msg3 = 0;
    if (mr0 != ((void*)0) && seL4_MessageInfo_get_length(msgInfo) > 0) {
        msg0 = *mr0;
    }
    if (mr1 != ((void*)0) && seL4_MessageInfo_get_length(msgInfo) > 1) {
        msg1 = *mr1;
    }
    if (mr2 != ((void*)0) && seL4_MessageInfo_get_length(msgInfo) > 2) {
        msg2 = *mr2;
    }
    if (mr3 != ((void*)0) && seL4_MessageInfo_get_length(msgInfo) > 3) {
        msg3 = *mr3;
    }
    arm_sys_send_recv(seL4_SysCall, dest, &dest, msgInfo.words[0], &info.words[0], &msg0, &msg1, &msg2, &msg3, 0);
    if (mr0 != ((void*)0)) {
        *mr0 = msg0;
    }
    if (mr1 != ((void*)0)) {
        *mr1 = msg1;
    }
    if (mr2 != ((void*)0)) {
        *mr2 = msg2;
    }
    if (mr3 != ((void*)0)) {
        *mr3 = msg3;
    }
    return info;
}

static inline seL4_MessageInfo_t seL4_ReplyRecv(seL4_CPtr src, seL4_MessageInfo_t msgInfo, seL4_Word *sender)
{
    seL4_MessageInfo_t info;
    seL4_Word badge;
    seL4_Word msg0;
    seL4_Word msg1;
    seL4_Word msg2;
    seL4_Word msg3;
    msg0 = seL4_GetMR(0);
    msg1 = seL4_GetMR(1);
    msg2 = seL4_GetMR(2);
    msg3 = seL4_GetMR(3);
    arm_sys_send_recv(seL4_SysReplyRecv, src, &badge, msgInfo.words[0], &info.words[0], &msg0, &msg1, &msg2, &msg3,
                      0);
    seL4_SetMR(0, msg0);
    seL4_SetMR(1, msg1);
    seL4_SetMR(2, msg2);
    seL4_SetMR(3, msg3);
    if (sender) {
        *sender = badge;
    }
    return info;
}

static inline void seL4_Yield(void)
{
    arm_sys_null(seL4_SysYield);
}

enum invocation_label {
    InvalidInvocation,
    UntypedRetype,
    TCBReadRegisters,
    TCBWriteRegisters,
    TCBCopyRegisters,
    TCBConfigure,
    TCBSetPriority,
    TCBSetMCPriority,
    TCBSetSchedParams,
    TCBSetIPCBuffer,
    TCBSetSpace,
    TCBSuspend,
    TCBResume,
    TCBBindNotification,
    TCBUnbindNotification,
    TCBSetTLSBase,
    TCBSetFlags,
    CNodeRevoke,
    CNodeDelete,
    CNodeCancelBadgedSends,
    CNodeCopy,
    CNodeMint,
    CNodeMove,
    CNodeMutate,
    CNodeRotate,
    CNodeSaveCaller,
    IRQIssueIRQHandler,
    IRQAckIRQ,
    IRQSetIRQHandler,
    IRQClearIRQHandler,
    DomainSetSet,
    DomainScheduleConfigure,
    DomainScheduleSetStart,
    nInvocationLabels
};

enum sel4_arch_invocation_label {
    ARMVSpaceClean_Data = nInvocationLabels,
    ARMVSpaceInvalidate_Data,
    ARMVSpaceCleanInvalidate_Data,
    ARMVSpaceUnify_Instruction,
    ARMSMCCall,
    nSeL4ArchInvocationLabels
};

enum arch_invocation_label {
    ARMPageTableMap = nSeL4ArchInvocationLabels,
    ARMPageTableUnmap,
    ARMPageMap,
    ARMPageUnmap,
    ARMPageClean_Data,
    ARMPageInvalidate_Data,
    ARMPageCleanInvalidate_Data,
    ARMPageUnify_Instruction,
    ARMPageGetAddress,
    ARMASIDControlMakePool,
    ARMASIDPoolAssign,
    ARMVCPUSetTCB,
    ARMVCPUInjectIRQ,
    ARMVCPUReadReg,
    ARMVCPUWriteReg,
    ARMVCPUAckVPPI,
    ARMIRQIssueIRQHandlerTrigger,
    ARMIRQIssueSGISignal,
    nArchInvocationLabels
};

seL4_Error
seL4_ARM_Page_Map(seL4_ARM_Page _service, seL4_CPtr vspace, seL4_Word vaddr, seL4_CapRights_t rights, seL4_ARM_VMAttributes attr)
{
 seL4_Error result;
 seL4_MessageInfo_t tag = seL4_MessageInfo_new(ARMPageMap, 0, 1, 3);
 seL4_MessageInfo_t output_tag;
 seL4_Word mr0;
 seL4_Word mr1;
 seL4_Word mr2;
 seL4_Word mr3;
 seL4_SetCap(0, vspace);
 mr0 = vaddr;
 mr1 = rights.words[0];
 mr2 = attr;
 mr3 = 0;
 output_tag = seL4_CallWithMRs(_service, tag,
  &mr0, &mr1, &mr2, &mr3);
 result = (seL4_Error) seL4_MessageInfo_get_label(output_tag);
 if (result != seL4_NoError) {
  seL4_SetMR(0, mr0);
  seL4_SetMR(1, mr1);
  seL4_SetMR(2, mr2);
  seL4_SetMR(3, mr3);
 }
 return result;
}

seL4_Error
seL4_ARM_Page_Unmap(seL4_ARM_Page _service)
{
 seL4_Error result;
 seL4_MessageInfo_t tag = seL4_MessageInfo_new(ARMPageUnmap, 0, 0, 0);
 seL4_MessageInfo_t output_tag;
 seL4_Word mr0;
 seL4_Word mr1;
 seL4_Word mr2;
 seL4_Word mr3;
 mr0 = 0;
 mr1 = 0;
 mr2 = 0;
 mr3 = 0;
 output_tag = seL4_CallWithMRs(_service, tag,
  &mr0, &mr1, &mr2, &mr3);
 result = (seL4_Error) seL4_MessageInfo_get_label(output_tag);
 if (result != seL4_NoError) {
  seL4_SetMR(0, mr0);
  seL4_SetMR(1, mr1);
  seL4_SetMR(2, mr2);
  seL4_SetMR(3, mr3);
 }
 return result;
}

seL4_Error
seL4_TCB_ReadRegisters(seL4_TCB _service, seL4_Bool suspend_source, seL4_Uint8 arch_flags, seL4_Word count, seL4_UserContext *regs)
{
 seL4_Error result;
 seL4_MessageInfo_t tag = seL4_MessageInfo_new(TCBReadRegisters, 0, 0, 2);
 seL4_MessageInfo_t output_tag;
 seL4_Word mr0;
 seL4_Word mr1;
 seL4_Word mr2;
 seL4_Word mr3;
 mr0 = (suspend_source & 0x1ull) | ((arch_flags & 0xffull) << 8);
 mr1 = count;
 mr2 = 0;
 mr3 = 0;
 output_tag = seL4_CallWithMRs(_service, tag,
  &mr0, &mr1, &mr2, &mr3);
 result = (seL4_Error) seL4_MessageInfo_get_label(output_tag);
 if (result != seL4_NoError) {
  seL4_SetMR(0, mr0);
  seL4_SetMR(1, mr1);
  seL4_SetMR(2, mr2);
  seL4_SetMR(3, mr3);
 }
 regs->pc = mr0;
 regs->sp = mr1;
 regs->spsr = mr2;
 regs->x0 = mr3;
 for (seL4_Word i = 4; i < count; i++) {
  ((seL4_Word *) &regs->x1)[i - 4] = seL4_GetMR(i);
 }
 return result;
}

seL4_Error
seL4_TCB_SetPriority(seL4_TCB _service, seL4_TCB authority, seL4_Word priority)
{
 seL4_Error result;
 seL4_MessageInfo_t tag = seL4_MessageInfo_new(TCBSetPriority, 0, 1, 1);
 seL4_MessageInfo_t output_tag;
 seL4_Word mr0;
 seL4_Word mr1;
 seL4_Word mr2;
 seL4_Word mr3;
 seL4_SetCap(0, authority);
 mr0 = priority;
 mr1 = 0;
 mr2 = 0;
 mr3 = 0;
 output_tag = seL4_CallWithMRs(_service, tag,
  &mr0, &mr1, &mr2, &mr3);
 result = (seL4_Error) seL4_MessageInfo_get_label(output_tag);
 if (result != seL4_NoError) {
  seL4_SetMR(0, mr0);
  seL4_SetMR(1, mr1);
  seL4_SetMR(2, mr2);
  seL4_SetMR(3, mr3);
 }
 return result;
}

seL4_Error
seL4_TCB_Suspend(seL4_TCB _service)
{
 seL4_Error result;
 seL4_MessageInfo_t tag = seL4_MessageInfo_new(TCBSuspend, 0, 0, 0);
 seL4_MessageInfo_t output_tag;
 seL4_Word mr0;
 seL4_Word mr1;
 seL4_Word mr2;
 seL4_Word mr3;
 mr0 = 0;
 mr1 = 0;
 mr2 = 0;
 mr3 = 0;
 output_tag = seL4_CallWithMRs(_service, tag,
  &mr0, &mr1, &mr2, &mr3);
 result = (seL4_Error) seL4_MessageInfo_get_label(output_tag);
 if (result != seL4_NoError) {
  seL4_SetMR(0, mr0);
  seL4_SetMR(1, mr1);
  seL4_SetMR(2, mr2);
  seL4_SetMR(3, mr3);
 }
 return result;
}

seL4_Error
seL4_TCB_Resume(seL4_TCB _service)
{
 seL4_Error result;
 seL4_MessageInfo_t tag = seL4_MessageInfo_new(TCBResume, 0, 0, 0);
 seL4_MessageInfo_t output_tag;
 seL4_Word mr0;
 seL4_Word mr1;
 seL4_Word mr2;
 seL4_Word mr3;
 mr0 = 0;
 mr1 = 0;
 mr2 = 0;
 mr3 = 0;
 output_tag = seL4_CallWithMRs(_service, tag,
  &mr0, &mr1, &mr2, &mr3);
 result = (seL4_Error) seL4_MessageInfo_get_label(output_tag);
 if (result != seL4_NoError) {
  seL4_SetMR(0, mr0);
  seL4_SetMR(1, mr1);
  seL4_SetMR(2, mr2);
  seL4_SetMR(3, mr3);
 }
 return result;
}

seL4_Error
seL4_CNode_Revoke(seL4_CNode _service, seL4_Word index, seL4_Uint8 depth)
{
 seL4_Error result;
 seL4_MessageInfo_t tag = seL4_MessageInfo_new(CNodeRevoke, 0, 0, 2);
 seL4_MessageInfo_t output_tag;
 seL4_Word mr0;
 seL4_Word mr1;
 seL4_Word mr2;
 seL4_Word mr3;
 mr0 = index;
 mr1 = (depth & 0xffull);
 mr2 = 0;
 mr3 = 0;
 output_tag = seL4_CallWithMRs(_service, tag,
  &mr0, &mr1, &mr2, &mr3);
 result = (seL4_Error) seL4_MessageInfo_get_label(output_tag);
 if (result != seL4_NoError) {
  seL4_SetMR(0, mr0);
  seL4_SetMR(1, mr1);
  seL4_SetMR(2, mr2);
  seL4_SetMR(3, mr3);
 }
 return result;
}

seL4_Error
seL4_CNode_Delete(seL4_CNode _service, seL4_Word index, seL4_Uint8 depth)
{
 seL4_Error result;
 seL4_MessageInfo_t tag = seL4_MessageInfo_new(CNodeDelete, 0, 0, 2);
 seL4_MessageInfo_t output_tag;
 seL4_Word mr0;
 seL4_Word mr1;
 seL4_Word mr2;
 seL4_Word mr3;
 mr0 = index;
 mr1 = (depth & 0xffull);
 mr2 = 0;
 mr3 = 0;
 output_tag = seL4_CallWithMRs(_service, tag,
  &mr0, &mr1, &mr2, &mr3);
 result = (seL4_Error) seL4_MessageInfo_get_label(output_tag);
 if (result != seL4_NoError) {
  seL4_SetMR(0, mr0);
  seL4_SetMR(1, mr1);
  seL4_SetMR(2, mr2);
  seL4_SetMR(3, mr3);
 }
 return result;
}

seL4_Error
seL4_CNode_Copy(seL4_CNode _service, seL4_Word dest_index, seL4_Uint8 dest_depth, seL4_CNode src_root, seL4_Word src_index, seL4_Uint8 src_depth, seL4_CapRights_t rights)
{
 seL4_Error result;
 seL4_MessageInfo_t tag = seL4_MessageInfo_new(CNodeCopy, 0, 1, 5);
 seL4_MessageInfo_t output_tag;
 seL4_Word mr0;
 seL4_Word mr1;
 seL4_Word mr2;
 seL4_Word mr3;
 seL4_SetCap(0, src_root);
 mr0 = dest_index;
 mr1 = (dest_depth & 0xffull);
 mr2 = src_index;
 mr3 = (src_depth & 0xffull);
 seL4_SetMR(4, rights.words[0]);
 output_tag = seL4_CallWithMRs(_service, tag,
  &mr0, &mr1, &mr2, &mr3);
 result = (seL4_Error) seL4_MessageInfo_get_label(output_tag);
 if (result != seL4_NoError) {
  seL4_SetMR(0, mr0);
  seL4_SetMR(1, mr1);
  seL4_SetMR(2, mr2);
  seL4_SetMR(3, mr3);
 }
 return result;
}

seL4_Error
seL4_CNode_Mint(seL4_CNode _service, seL4_Word dest_index, seL4_Uint8 dest_depth, seL4_CNode src_root, seL4_Word src_index, seL4_Uint8 src_depth, seL4_CapRights_t rights, seL4_Word badge)
{
 seL4_Error result;
 seL4_MessageInfo_t tag = seL4_MessageInfo_new(CNodeMint, 0, 1, 6);
 seL4_MessageInfo_t output_tag;
 seL4_Word mr0;
 seL4_Word mr1;
 seL4_Word mr2;
 seL4_Word mr3;
 seL4_SetCap(0, src_root);
 mr0 = dest_index;
 mr1 = (dest_depth & 0xffull);
 mr2 = src_index;
 mr3 = (src_depth & 0xffull);
 seL4_SetMR(4, rights.words[0]);
 seL4_SetMR(5, badge);
 output_tag = seL4_CallWithMRs(_service, tag,
  &mr0, &mr1, &mr2, &mr3);
 result = (seL4_Error) seL4_MessageInfo_get_label(output_tag);
 if (result != seL4_NoError) {
  seL4_SetMR(0, mr0);
  seL4_SetMR(1, mr1);
  seL4_SetMR(2, mr2);
  seL4_SetMR(3, mr3);
 }
 return result;
}
