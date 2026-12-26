From L3 Require lin3e223_place lin3e227_start lin3e255_tick lin3e257_budget lin3e257_forget lin3e257_measured lin3e27_geo lin3e288_reserve lin3e39_inst lin3e41_tow lin3e540_blocks lin3e540_entry lin3e544_align lin3e544_head lin3e545_date lin3e549_bounds lin3e549_second lin3e549_weight lin3e551_call lin3e551_gap lin3e551_path lin3e551_read lin3e556_head.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e288_reserve.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e257_budget lin3e549_weight lin3e257_forget lin3e255_tick lin3e257_measured lin3e223_place lin3e549_bounds lin3e549_second lin3e545_date lin3e544_head lin3e544_align lin3e540_blocks lin3e540_entry lin3e551_read.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e227_start lin3e551_path lin3e551_gap lin3e551_call lin3e544_head.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K onCall.
From L3 Require Import lin3e540_blocks.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
From L3 Require Import lin3e556_head lin3e257_forget.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent onCall.
Local Open Scope nat_scope.
Local Opaque atR moveR lin3e504_hist.due lin3e505_pay.exitPay lin3e257_div.token lin3e525_tick.lastPaid.
Definition rootCall k u z :=
 rootShape k (callDate u) z /\
 exists v,restoredHead k u v /\
   sight k (callDate u) z=atR (lowD k 3) 3 (sight k (launch u) v).
Lemma from_schedule k u j b e w :
 6<=k -> schedule k 0 (callDate u) true (firstHeight k) (zStart k j) b e w ->
 rootCall k u w.
Proof.
 intros K T. split;[exact (preserve_root _ _ _ _ _ _ _ _ _ K (root_seed k j) T)|].
 destruct (split_schedule k 0 (launch u) 3 _ _ _ _ _ _ T) as (a & p & z & S0 & R).
 destruct (layout_at _ _ _ _ _ _ S0) as (d & D & _).
 exists z. split;[exact (scheduled_gap _ _ _ _ _ _ K S0)|].
 exact (sight_path k (launch u) 3 a p z b e w d K ltac:(unfold launch;lia) R
    (preserve_root _ _ _ _ _ _ _ _ _ K (root_seed k j) S0) D).
Qed.
Lemma call_fields k u z :
 rootCall k u z -> visible z=expected k u /\
 exists G,rich (upperP k) G /\ Z.of_N G=normalGap k u /\ onCall k u z=rootSend k u G.
Proof.
 intros (_ & v & (G & E & F & H) & A).
 unfold sight in A. rewrite E in A. split.
 - unfold expected. rewrite <-H,N2Z.id. exact (f_equal (@snd Z fields) A).
 - exists G. split;[exact F|]. split;[exact H|].
   unfold onCall,sight. rewrite A. reflexivity.
Qed.
Local Transparent kap3K.
Lemma as_upper k r :
 upMass (lowD k 3) r=vL lam3 (kap3K k) r.
Proof.
 rewrite lam3_eq,kap3K_eq. unfold upMass.
 refine (f_equal2 (fun l c=>vL l c r) _ _).
 - apply f_equal. reflexivity.
 - cbv beta iota zeta delta [lowD root dlam dkap dP]. reflexivity.
Qed.
