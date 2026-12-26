From L3 Require lin3e15_ucls lin3e229_hit lin3e27_geo lin3e28_cert lin3e34_tr lin3e41_tow lin3e42_fast lin3e503_direct lin3e525_tick lin3e8_arith lin3h30_ladder.
From L3 Require Import lin3e8_arith.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e28_cert.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e229_hit lin3e42_fast lin3h30_ladder lin3e34_tr lin3e27_geo lin3e525_tick lin3e15_ucls lin3e503_direct.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Definition cfL (l:Z) (u k:nat) : Z := muL l^Z.of_nat k*l^Z.of_nat (u-k).
Lemma cf_zero l u : cfL l u 0=l^Z.of_nat u.
Proof. unfold cfL. replace (u-0)%nat with u by lia. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. ring. Qed.
Lemma cf_next l u k : (k<=u)%nat -> cfL l (S u) (S k)=4*cfL l (S u) k-3*cfL l u k.
Proof.
 intros H. unfold cfL. replace (S u-S k)%nat with (u-k)%nat by lia. replace (S u-k)%nat with (S (u-k)) by lia.
 rewrite !Nat2Z.inj_succ,!Z.pow_succ_r by lia. unfold muL. ring.
Qed.
Lemma cf_pos l u k : 4<=l -> 1<=cfL l u k.
Proof.
 intro L. unfold cfL.
 assert (0<muL l^Z.of_nat k) by (apply Z.pow_pos_nonneg;unfold muL;lia).
 assert (0<l^Z.of_nat (u-k)) by (apply Z.pow_pos_nonneg;lia). nia.
Qed.
Lemma cf_order l u1 k1 u2 k2 : 4<=l -> (k1<=k2)%nat -> (u1-k1<=u2-k2)%nat -> cfL l u1 k1<=cfL l u2 k2.
Proof.
 intros L H1 H2. unfold cfL.
 assert (M0:0<muL l) by (unfold muL;lia).
 assert (HA:muL l^Z.of_nat k1<=muL l^Z.of_nat k2) by (apply Z.pow_le_mono_r;[exact M0|lia]).
 assert (HB:l^Z.of_nat (u1-k1)<=l^Z.of_nat (u2-k2)) by (apply Z.pow_le_mono_r;lia).
 assert (M1:0<muL l^Z.of_nat k1) by (apply Z.pow_pos_nonneg;lia).
 assert (W1:0<l^Z.of_nat (u1-k1)) by (apply Z.pow_pos_nonneg;lia).
 revert HA HB M1 W1. generalize (muL l^Z.of_nat k1),(muL l^Z.of_nat k2),(l^Z.of_nat (u1-k1)),(l^Z.of_nat (u2-k2)). intros. nia.
Qed.
Lemma cf_split l u n : (n<=u)%nat -> l^Z.of_nat u=l^Z.of_nat n*l^Z.of_nat (u-n).
Proof. intro H. rewrite <-Z.pow_add_r by lia. f_equal. lia. Qed.
Local Opaque lin3e257_exit.exitR lin3e288_reserve.hold lin3h24_two.ownOf lin3h24_two.keep lin3e288_reserve.save lin3e271_full.train_cost hitValue.
Section RowLine.
Variable e : ldat.
Variable W : Z.
Variable x : nat -> Z.
Variable U : nat.
Local Notation P := (dP e).
Local Notation l := (dlam e).
Local Notation kp := (dkap e).
Definition massG (c v:Z) : Prop := vL l kp v=c*W.
Definition okG (v:Z) : Prop := dlo e<=v<=dM e /\ LandG (dcl e) P (Z.to_N v) /\ merge_test P (dD0 e) v.
Fixpoint ladderG (u k:nat) (rs:list Z) : Prop :=
 match rs with
 | [] => True
 | v::t => massG (cfL l u k) v /\ ladderG u (S k) t
 end.
Hypothesis HD : LvD e.
Hypothesis HR : RegA P.
Hypothesis H4 : (4<=P)%nat.
Hypothesis Hl : 4<=l.
Hypothesis HW : 0<=W.
Hypothesis Hin : forall u, (u<=U)%nat -> massG (l^Z.of_nat u) (x u).
Hypothesis Htest : forall u k v, (k<=u)%nat -> (u+k<=U)%nat -> massG (cfL l u k) v -> okG v.
Hypothesis Hcert : forall u1 k1 u2 k2 b c d, massG (cfL l u1 k1) b -> massG (cfL l u2 k2) c -> 0<=hitY P b c d ->
 winC (2*S P+2) (dkc e) (djc e) (dkk e) (Z.to_N (hitY P b c d) mod 4^N.of_nat (S (djc e)))=true.
Lemma mass_mixG c1 c0 r a : massG c1 r -> massG c0 a -> massG (4*c1-3*c0) (4*r-3*a).
Proof. unfold massG,vL. intros A B. replace ((l-1)*(4*r-3*a)+kp) with (4*((l-1)*r+kp)-3*((l-1)*a+kp)) by ring. rewrite A,B. ring. Qed.
Lemma mass_leG c1 c2 b d : massG c1 b -> massG c2 d -> c1<=c2 -> b<=d.
Proof.
 unfold massG,vL. intros A B O. assert (X:c1*W<=c2*W) by (apply Z.mul_le_mono_nonneg_r;lia).
 apply (Z.mul_le_mono_pos_l _ _ (l-1));lia.
Qed.
Lemma ladder_trG u K0 rs : forall k r, (k+length rs<=S u)%nat -> massG (cfL l (S u) k) r ->
 ladderG u k rs -> ladderG (S u) k (trR K0 r (map (gOut K0) rs)).
Proof.
 induction rs as [|a rs IH];intros k r H A L.
 - exact (conj A I).
 - destruct L as [B L].
   change (massG (cfL l (S u) k) r /\ ladderG (S u) (S k) (trR K0 (gOut K0 a+4*r-K0) (map (gOut K0) rs))).
   split;[exact A|].
   assert (H2:(S k+length rs<=S u)%nat) by (cbn [length] in H;lia).
   apply (IH (S k) _ H2);[|exact L]. rewrite (cf_next l u k) by lia.
   replace (gOut K0 a+4*r-K0) with (4*r-3*a) by (unfold gOut;ring).
   exact (mass_mixG _ _ r a A B).
Qed.
Lemma ladder_newG u P0 r rs : (length rs<=S u)%nat -> massG (l^Z.of_nat (S u)) r ->
 ladderG u 0 rs -> ladderG (S u) 0 (newL P0 r rs).
Proof. intros H A L. unfold newL. apply ladder_trG;[lia|rewrite cf_zero;exact A|exact L]. Qed.
Lemma ladder_cutG u rs : forall k, ladderG u k rs -> ladderG u k (removelast rs).
Proof.
 induction rs as [|a rs IH];intros k L;[exact I|].
 destruct rs as [|b rs];[exact I|]. change (removelast (a::b::rs)) with (a::removelast (b::rs)).
 destruct L as [A L]. split;[exact A|exact (IH _ L)].
Qed.
Lemma ladder_lastG u rs : forall k, rs<>[] -> ladderG u k rs -> massG (cfL l u (k+length rs-1)) (last rs 0).
Proof.
 induction rs as [|a rs IH];intros k N L;[congruence|].
 destruct L as [A L]. destruct rs as [|b rs].
 - cbn [last length]. replace (k+1-1)%nat with k by lia. exact A.
 - change (last (a::b::rs) 0) with (last (b::rs) 0).
   replace (k+length (a::b::rs)-1)%nat with (S k+length (b::rs)-1)%nat by (cbn [length];lia).
   apply IH;[discriminate|exact L].
Qed.
Lemma paid_massG u P0 r rs : (length rs<=S u)%nat -> massG (l^Z.of_nat (S u)) r -> ladderG u 0 rs ->
 massG (cfL l (S u) (length rs)) (lastPaid P0 r rs).
Proof.
 intros H A L. pose proof (ladder_newG u P0 r rs H A L) as L1.
 pose proof (newL_length P0 r rs) as N. unfold lastPaid.
 replace (length rs) with (0+length (newL P0 r rs)-1)%nat by lia.
 apply ladder_lastG;[|exact L1]. intros E. rewrite E in N. discriminate.
Qed.
Lemma ok_budgetedG r rs : Forall okG rs -> Forall okG (newL P r rs) -> budgeted e r rs.
Proof.
 intros Frs Fnew. split;[exact HD|]. split;[exact H4|]. split.
 - eapply Forall_impl;[|exact Frs]. intros v Gv. exact (proj1 Gv).
 - eapply Forall_impl;[|exact Fnew]. intros v (X & Y & _). exact (conj X Y).
Qed.
End RowLine.
