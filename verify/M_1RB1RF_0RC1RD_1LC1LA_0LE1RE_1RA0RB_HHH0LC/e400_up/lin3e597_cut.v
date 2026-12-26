From L3 Require lin3e40_w4 lin3e550_first lin3e565_seed lin3e565_tail lin3e566_law lin3e567_age lin3e567_exact lin3e567_order lin3e568_cut lin3e568_lead lin3e597_mass lin3e597_order.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e550_first lin3e565_seed lin3e565_tail lin3e40_w4 lin3e566_law lin3e567_age lin3e567_order lin3e567_exact lin3e568_cut lin3e597_mass lin3e597_order lin3e568_lead.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice lin3e554_guard.upperValue lin3e555_age.ageValue lin3e230_cost.thirdGap lin3e257_div.bill lin3e227_upper.tollL lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save.
Lemma priced_regular k x h :
 6<=k -> firstPrice k x -> h<thirdLength x ->
 (thirdOK k h <-> (thirdMarker k h (h/2)<=M4K k)%Z).
Proof.
 intros K X H. unfold thirdOK,fitsThird.
 rewrite <-(test_regular k x h (h/2) K X H),(formula_regular k x h K X H). reflexivity.
Qed.
Lemma earlier_regular k x h t :
 6<=k -> firstPrice k x -> t<thirdLength x -> h<=t -> thirdOK k t -> thirdOK k h.
Proof.
 intros K X H B. rewrite (priced_regular k x h K X ltac:(lia)),(priced_regular k x t K X H).
 intro U. eapply Z.le_trans;[|exact U].
 apply (order_regular k x h (h/2) t (t/2) K X H);try assumption.
 - pose proof (Nat.Div0.mul_div_le h 2);lia.
 - pose proof (Nat.Div0.mul_div_le t 2);lia.
 - apply Nat.div_le_mono;lia.
Qed.
Definition thirdLimit k x y :=
 1<=y /\ y<=thirdLength x /\ forall h,h<thirdLength x -> (thirdOK k h <-> h<y).
Theorem regular_limit k x :
 6<=k -> firstPrice k x -> exists! y,thirdLimit k x y.
Proof.
 intros K X. pose proof (proj1 (proj2 (second_before_root k x K X))) as P.
 pose proof (third_tail x ltac:(lia)) as J. unfold thirdDate in J.
 set (q:=thirdLength x) in *.
 assert (B:thirdOK k 0).
 { apply (proj2 (priced_regular k x 0 K X ltac:(fold q;lia))).
   unfold thirdMarker. rewrite marker_zero by exact third_growth.
   exact (proj2 (proj1 (band_regular k x K X))). }
 assert (A:forall h,h<=q -> (h<q -> ~thirdOK k h) -> exists y,thirdLimit k x y).
 { intros h. induction h as [|h IH];intros L N;[exfalso;apply N;[lia|exact B]|].
   destruct (Z_le_dec (thirdMarker k h (h/2)) (M4K k)) as [U|U].
   - pose proof (proj2 (priced_regular k x h K X ltac:(fold q;lia)) U) as F.
     exists (S h). split;[lia|]. split;[exact L|]. intros t T. fold q in T.
     split.
     + intros V. apply Nat.lt_nge. intro Y.
       exact (N ltac:(lia) (earlier_regular k x (S h) t K X T Y V)).
     + intro W. exact (earlier_regular k x t h K X ltac:(fold q;lia) ltac:(lia) F).
   - apply IH;[lia|]. intros _ F. exact (U (proj1 (priced_regular k x h K X ltac:(fold q;lia)) F)). }
 destruct (A q (le_n _) (fun H=>False_rect _ (Nat.lt_irrefl _ H))) as [y Y].
 exists y. split;[exact Y|]. intros z Z0.
 destruct Y as (_ & L & F). destruct Z0 as (_ & M & G).
 destruct (Nat.lt_trichotomy z y) as [V|[V|V]].
 - exact (False_rect _ (Nat.lt_irrefl z (proj1 (G z ltac:(lia)) (proj2 (F z ltac:(lia)) V)))).
 - lia.
 - exact (False_rect _ (Nat.lt_irrefl y (proj1 (F y ltac:(lia)) (proj2 (G y ltac:(lia)) V)))).
Qed.
Lemma limit_guard k x y :
 thirdLimit k x y -> (firstThird k x y \/ y=thirdLength x).
Proof.
 intros (B & L & F). destruct (Nat.eq_dec y (thirdLength x));[now right|].
 left. split;[exact B|]. split;[lia|exact F].
Qed.
Theorem limit_bound k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y ->
 (1201*Z.of_nat (y-1)<300*Z.of_nat x)%Z.
Proof.
 intros K X (B & L & F). pose proof (proj1 (proj2 (second_before_root k x K X))). pose proof (third_tail x ltac:(lia)) as T.
 apply (early_refusal k);[exact K|exact X|unfold thirdDate in T;lia|].
 exact (proj2 (F (y-1) ltac:(lia)) ltac:(lia)).
Qed.
Lemma strict_limit k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y ->
 (19216<=Z.of_nat x)%Z -> firstThird k x y.
Proof.
 intros K X Y L. destruct (limit_guard _ _ _ Y) as [A|A];[exact A|].
 pose proof (third_tail x ltac:(lia)) as T. unfold thirdDate in T.
 pose proof (limit_bound k x y K X Y). pose proof (proj1 Y). lia.
Qed.
