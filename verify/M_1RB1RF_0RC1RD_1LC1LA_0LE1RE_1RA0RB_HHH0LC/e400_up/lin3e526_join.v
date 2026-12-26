From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e224_rear lin3e227_relay lin3e255_depth lin3e277_rows lin3e41_tow lin3e525_bridge lin3e525_depth lin3e525_relay lin3e526_path lin3e526_stop lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e41_tow.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e227_relay.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e221_loop lin3e224_rear.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K balanceAt lin3e504_age.aged lin3e257_div.token.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K balanceAt lin3e504_age.aged lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e504_hist.due.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K balanceAt.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque upperP balanceAt lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque upperP balanceAt.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope Z_scope.
Local Opaque lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Transparent upperP.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K upperP lin3e504_age.aged lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K balanceAt lin3e504_age.aged lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e504_hist.due.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e504_age.aged lin3e504_hist.due upperP.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
Local Open Scope Z_scope.
Local Opaque lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3 lin3e237_amount.budget3.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope nat_scope.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope nat_scope.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope nat_scope.
Local Opaque upperP.
From L3 Require Import lin3e277_rows.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent upperP.
Local Opaque lin3e237_amount.budget3 lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3.
From L3 Require Import lin3e255_depth.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque balanceAt.
From L3 Require Import lin3e525_bridge lin3e525_relay lin3e525_depth.
Local Open Scope nat_scope.
Local Transparent balanceAt.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e504_hist.due.
From L3 Require Import lin3e277_rows.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e257_gate.outR lin3e229_hit.hitValue lin3e9_unit.KR.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e227_relay.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR lin3e257_div.token lin3e257_div.bill lin3e9_unit.KR lin3e230_cost.thirdGap lin3e229_hit.hitValue lin3e237_value.price3.
From L3 Require Import lin3e227_relay lin3e526_stop lin3e224_rear.
Local Open Scope nat_scope.
Local Opaque balanceAt lin3e9_inv.btoks lin3e222_child.afterChild.
From L3 Require Import lin3e526_path.
Local Open Scope nat_scope.
Definition atShort n Fb R Q ds ss dst :=
 let ka:=level n in let i:=20+8*Q in let t:=3+2*Q in
 exists u x, carryData ka (i+8) (S (S t)) u x /\
 stopped_rows ds ss (balanceAt ka i t) u x (freeLeft n Fb Q) R dst.
Theorem free_stop n Fb R Q d ds row t c :
 let ka:=level n in
 dP d=upperP ka ->
 stops d ds row t (balanceAt ka (20+8*Q) (3+2*Q)) ->
 freeAt n Fb R Q (zoneT (d::ds) (row::t) []) c ->
 exists dst, c -[tm]->+ dst /\ atShort n Fb R Q (d::ds) (row::t) dst.
Proof.
 intros ka E H F.
 destruct (free_up _ _ _ _ _ _ F) as (u & x & Y & A & B & C & ->).
 pose proof (stops_sound _ _ _ _ _ H) as Run. unfold run_rows in Run.
 rewrite E in Run.
 destruct (Run u x Y B C (freeLeft n Fb Q) R) as (dst & P & D).
 exists dst. split;[exact P|exists u,x;auto].
Qed.
Definition ShortBlock p :=
 forall n Fb R Q q z d ds row t c,
 let ka:=level n in let J:=Q+q in
 q<p ->
 (0<q -> roomAt n (J-1)) ->
 bills ka Q q z (zoneT (d::ds) (row::t) []) ->
 dP d=upperP ka ->
 stops d ds row t (balanceAt ka (20+8*J) (3+2*J)) ->
 freeAt n Fb R Q z c ->
 exists dst, c -[tm]->+ dst /\ atShort n Fb R J (d::ds) (row::t) dst.
Theorem short_successor p :
 0<p -> FreeBlock p -> ShortBlock p -> ShortBlock (p+p).
Proof.
 intros P F IH n Fb R Q q z d ds row t c ka J I M U E V H.
 destruct (lt_dec q p) as [L|L].
 - exact (IH _ _ _ _ _ _ _ _ _ _ _ L M U E V H).
 - replace q with (p+(q-p)) in U by lia.
   destruct (proj1 (bills_cut _ _ _ _ _ _) U) as (w & A & B).
   destruct (F n Fb R Q _ w c (earlier_room n (Q+p-1) (J-1) ltac:(unfold J;lia) (M ltac:(lia))) A H)
     as (mid & X & Y).
   replace J with (Q+p+(q-p)) in M,V |- * by (unfold J;lia).
   destruct (IH n Fb R (Q+p) (q-p) w d ds row t mid ltac:(lia)
      (fun _=>M ltac:(lia)) B E V Y) as (dst & T & D).
   exists dst. exact (conj (progress_trans _ _ _ _ X T) D).
Qed.
Definition DepthWithShort depth := FreeDepthInv depth /\ ShortBlock (turns depth).
Theorem depth_with_short depth : 3<=depth -> DepthWithShort depth.
Proof.
 intro D. induction D as [|depth D IH].
 - split;[exact block_one|].
   intros n Fb R Q q z d ds row t c ka J I M U E V H.
   change (q<1) in I. assert (q=0) by lia. subst q. unfold J in *.
   rewrite Nat.add_0_r in *. cbn [bills] in U. subst z.
   exact (free_stop _ _ _ _ _ _ _ _ _ E V H).
 - destruct IH as [F S0]. split;[exact (free_successor _ D F)|].
   rewrite double_turns by exact D. apply short_successor;[|exact F|exact S0].
   unfold turns. pose proof (Nat.pow_nonzero 2 (depth-3) ltac:(lia));lia.
Qed.
