From L3 Require lin3e267_class lin3e273_local lin3e35_kap lin3e39_inst lin3e40_w4 lin3e41_fin lin3e41_tow lin3e42_fast lin3e437_six lin3e514_deficit lin3e521_scale lin3e550_first lin3e554_source lin3e564_request lin3e565_seed lin3e565_tail lin3e566_core lin3e566_law lin3e572_real lin3e572_step lin3e573_guard lin3e573_order lin3e573_scan lin3e574_hit lin3e576_mixed lin3e577_depth lin3e577_embed lin3e577_third lin3e578_four lin3e597_bound lin3e597_cut lin3e597_fund lin3e597_land.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e39_inst lin3e42_fast lin3e35_kap lin3e273_local lin3e550_first lin3e41_fin lin3e514_deficit lin3e437_six lin3e554_source lin3e521_scale lin3e564_request lin3e565_seed lin3e566_core lin3e565_tail lin3e40_w4 lin3e566_law lin3e572_step lin3e572_real lin3e573_order lin3e573_guard lin3e574_hit lin3e576_mixed lin3e577_depth lin3e577_embed lin3e577_third lin3e597_cut lin3e597_fund lin3e597_bound lin3e597_land lin3e573_scan lin3e267_class lin3e578_four.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lam3 kap3K lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice lin3e554_guard.upperValue lin3e555_age.ageValue lin3e230_cost.thirdGap lin3e257_div.bill lin3e227_upper.tollL lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save lin3e252_amount.budget4 lamT kapT.
Lemma space_third k : 7<=k ->
 spacing (thirdSize k) (riseHeight k) /\ S (thirdSize k)+2<=riseHeight k.
Proof.
 intro K. pose proof (start_spacing k) as R.
 destruct (spacing_step _ _ R) as (A & _ & F).
 unfold thirdSize,riseHeight. split;[apply F|lia].
 rewrite exponent_distance. unfold P0K. lia.
Qed.
Lemma regular_allow4 k w x g :
 7<=k -> lin3e273_local.landing (d4K k w w 0) x g -> allows (highD k) x g.
Proof.
 intros K A. exists (d4K k w w 0). split;[exact (lvg4_K k ltac:(lia))|].
 cbv beta iota zeta delta [highD d4K dP dlam dkap dcl dlo dM dD0].
 do 7 (split;[reflexivity|]). exact A.
Qed.
Theorem regular_gate4 k x y :
 7<=k -> firstPrice k x -> thirdLimit k x y ->
 combinedGate (highD k) (thirdValue k 0).
Proof.
 intros K X Y. pose proof (minimum_regular k x y ltac:(lia) X Y) as U.
 pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as Size0. pose proof (proj1 (proj2 Y)) as Bound0.
 split;[intros u H;exact (proj2 (fund_regular k x y u ltac:(lia) X Y ltac:(lia)) ltac:(lia))|].
 destruct (regular_landing4 k x y 1 K X Y ltac:(lia) eq_refl) as [w W].
 split;[exact (regular_allow4 k w _ _ K W)|].
 exact (proj2 (regular_bounds4 k x y 1 K X Y ltac:(lia))).
Qed.
Theorem regular_guard4 k x y i m :
 7<=k -> firstPrice k x -> thirdLimit k x y ->
 (thirdWide k x i m <-> nextHeight k+3<=i /\ thirdDate m<=y).
Proof.
 intros K X Y. pose proof (proj1 (proj2 Y)) as L0. unfold thirdWide. rewrite (start_regular k x ltac:(lia) X). split.
 - intros (_ & _ & _ & A & F & G & D & Cap). split;[exact Cap|].
   apply Nat.le_ngt. intro U.
   pose proof (wide_funded (highD k) (thirdValue k 0) m (conj A (conj F G)) y
     ltac:(unfold thirdDate,maxAge in *;lia)) as B.
   exact (Nat.lt_irrefl y (proj1 (fund_regular k x y y ltac:(lia) X Y ltac:(lia)) B)).
 - intros [Cap H].
   split;[exact (regA_PL k 3 ltac:(lia))|]. split;[exact (proj1 (space_third k K))|].
   split;[exact (third_spare k)|]. split;[exact (proj1 (lone_funded _ _) (proj2 (fund_regular k x y 0 ltac:(lia) X Y ltac:(pose proof (proj1 Y);lia)) (proj1 Y)))|].
   split;[exact (regular_gate4 k x y K X Y)|].
   split;[|exact (conj (Nat.le_trans _ _ _ H L0) Cap)].
   intros l L. assert (U:localDate l+3<y) by (unfold thirdDate,localDate in *;lia).
   split.
   + intros u B. exact (proj2 (fund_regular k x y u ltac:(lia) X Y ltac:(lia)) ltac:(lia)).
   + assert (M:localDate l mod 4=1).
     { symmetry. apply (Nat.mod_unique _ _ (1+l));unfold localDate;lia. }
     destruct (regular_landing4 k x y (localDate l) K X Y U M) as [w W].
     exact (regular_allow4 k w _ _ K W).
Qed.
Lemma regular_third_link k x y i :
 7<=k -> firstPrice k x -> thirdLimit k x y -> nextHeight k+3<=i ->
 wideLink i (thirdData k x) (fourthData k y).
Proof.
 intros K X Y Cap.
 destruct (ch45_K k 0 0 0 0 0 0 ltac:(lia)) as (P & B & C & _).
 split.
 - split;[exact P|]. split;[exact B|]. rewrite kapLv_unf. exact C.
 - split.
   + change (nextBase (highD k) (thirdValue k 0)=nextBase (highD k)
       (nextBase (secondD k) (initialUpper k))).
     rewrite (start_regular k x ltac:(lia) X). reflexivity.
   + split;[reflexivity|]. pose proof (minimum_regular k x y ltac:(lia) X Y).
     pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as Size0.
     exact (proj2 (regular_guard4 k x y i (thirdLength y) K X Y)
       (conj Cap (proj1 (third_tail y ltac:(lia))))).
Qed.
