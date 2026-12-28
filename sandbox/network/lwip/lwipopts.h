/*
 * Settings of lwIP, the network domain's TCP/IP stack: IPv4, TCP and DNS over the serial
 * line, for a few outgoing connections. What the domain does not use is left out, because the
 * stack reads bytes from outside the system. src/include/lwip/opt.h has the defaults.
 */

#ifndef LWIPOPTS_H
#define LWIPOPTS_H

/* One thread, which calls the stack's functions directly. */
#define NO_SYS 1
#define SYS_LIGHTWEIGHT_PROT 0
#define LWIP_SOCKET 0
#define LWIP_NETCONN 0

/* Protocols. The line has two ends, so there is no Ethernet or address resolution. */
#define LWIP_IPV4 1
#define LWIP_IPV6 0
#define LWIP_TCP 1
#define LWIP_UDP 1 /* for DNS only */
#define LWIP_DNS 1
#define LWIP_RAW 0
#define LWIP_ICMP 0
#define LWIP_ARP 0
#define LWIP_ETHERNET 0
#define IP_REASSEMBLY 0
#define IP_FRAG 0
#define IP_FORWARD 0
#define IP_OPTIONS_ALLOWED 0
#define LWIP_STATS 0

/* Memory, all of it static: a connection for each service, and a window of four packets.
 * The heap holds copies of what the relay sends until the other end has it. */
#define MEM_ALIGNMENT 8
#define MEM_SIZE (32 * 1024)
#define MEMP_NUM_TCP_PCB 3
#define MEMP_NUM_TCP_PCB_LISTEN 1
#define MEMP_NUM_UDP_PCB 1
#define MEMP_NUM_TCP_SEG 24
#define PBUF_POOL_SIZE 16
#define TCP_MSS 1460
#define TCP_WND (4 * TCP_MSS)
#define TCP_SND_BUF (4 * TCP_MSS)
#define TCP_SND_QUEUELEN 16

/* Look-ups of names. There is no source of random numbers here, so an answer can be forged. The
 * tool servers check whom they have reached, by its certificate. */
#define LWIP_DNS_SECURE 0
#define DNS_MAX_SERVERS 1
#define DNS_TABLE_SIZE 8 /* more than the services, for look-ups that nobody waits for any more */

#endif /* LWIPOPTS_H */
