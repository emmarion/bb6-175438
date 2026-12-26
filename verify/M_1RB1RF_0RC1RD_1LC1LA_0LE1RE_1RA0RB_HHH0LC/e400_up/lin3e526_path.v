From L3 Require lin3b1_jump lin3d31_orbit lin3e137_cnt lin3e20_zone lin3e221_blocks lin3e221_loop lin3e222_child lin3e223_eight lin3e223_place lin3e224_rear lin3e227_relay lin3e230_enter lin3e360_open lin3e368_origin lin3e494_front lin3e500_amount lin3e502_date lin3e525_bridge lin3e96_ind lin3e9_inv lin3e9_unit lin3r_round.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b1_jump lin3e9_unit lin3e9_inv lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e223_place.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e502_date lin3e227_relay.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e368_origin lin3e221_loop lin3e137_cnt lin3e96_ind lin3e500_amount lin3e221_blocks lin3e222_child lin3e223_eight lin3e224_rear lin3e360_open.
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
From L3 Require Import lin3e230_enter lin3e494_front.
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
Local Opaque KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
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
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent upperP.
From L3 Require Import lin3e500_amount.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque balanceAt.
From L3 Require Import lin3e525_bridge.
Local Open Scope nat_scope.
Local Transparent balanceAt.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e504_hist.due.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e257_gate.outR lin3e229_hit.hitValue KR.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b1_jump lin3e9_unit lin3e9_inv lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e227_relay.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR lin3e257_div.token lin3e257_div.bill KR lin3e230_cost.thirdGap lin3e229_hit.hitValue lin3e237_value.price3.
From L3 Require Import lin3e227_relay lin3e368_origin lin3e224_rear lin3e222_child.
Local Open Scope nat_scope.
Local Opaque balanceAt btoks afterChild.
Definition freeLeft n Fb Q :=
 let ka:=level n in let i:=20+8*Q in let t:=3+2*Q in
 let b:=i+8+6 in let a:=S (S (S (S t))) in
 if Q <? first_date ka then ls (from_index (S n) Fb (i+16)) (btoks (stripe ka b a))
 else ls (restAt ka false (cntA (S n) false) (18+4*Q) (Lres (S n) Fb)) (btoks (blocks ka b a)).
Lemma free_up n Fb R Q z c :
 let ka:=level n in let i:=20+8*Q in let t:=3+2*Q in
 freeAt n Fb R Q z c ->
 exists u x Y, carryData ka (i+8) (S (S t)) u x /\
 (u<=2*LpN (S (upperP ka)))%N /\
 (Z.of_N Y-Z.of_N (bOf (S (upperP ka)) u)=balanceAt ka i t)%Z /\
 c=upAt (upperP ka) (freeLeft n Fb Q) u x Y (denZ (upperP ka) z R).
Proof.
 intros ka i t. unfold freeAt,freeLeft. fold ka i t.
 destruct (Q <? first_date ka).
 - intros (_ & u & x & C & V & ->).
   exists u,x,(N.of_nat (afterChild ka (lin3e500_amount.saved_gap ka i t))).
   pose proof (proj1 C) as T. rewrite upperSize in T,V.
   refine (conj C (conj T (conj _ _))).
   + fold ka i t in V. lia.
   + unfold ascent,upAt. rewrite upperSize,Nat2N.id,lin3d31_orbit.phiO_N. reflexivity.
 - intros (_ & _ & _ & G & A & s & m & u & x & B & C & ->).
   assert (K:3<=ka) by (unfold ka,level;lia).
   pose proof (relay_guard _ _ _ _ _ _ _ K G A B C) as D.
   pose proof (proj1 C) as T. rewrite upperSize in D,T.
   exists u,x,(N.of_nat (afterChild ka (newGap ka (nextEight i) (twoExtra t) s m))).
   refine (conj C (conj T (conj _ _))).
   + fold ka i t in D. lia.
   + unfold ascent,upAt. rewrite upperSize,Nat2N.id,lin3d31_orbit.phiO_N. reflexivity.
Qed.
