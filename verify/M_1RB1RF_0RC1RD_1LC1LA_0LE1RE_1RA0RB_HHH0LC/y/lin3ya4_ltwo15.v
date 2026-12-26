(* lin3ya4_ltwo15 (stage lin3ya4; section Two of lin3ya4_ltwo with its bound contact <= 4 X widened to 15 X, the bound its lemma lin3ya6_gone.raised_two asks): THE KINDS OF ROW TWO ONE CALL LATER, behind an occupied root at C = 3 mod 4 of any price up to 15 X.
   The three theorems of lin3ya4_ltwo are the instances contact <= 4 X.   No level cap; no level, no step bound. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3ya6_gone lin3xu0_state lin3xu0_row lin3f57_rear lin3f56_lean lin3w36_row lin3f26_generic lin3xt3_two lin3ya8_z_xt3_two lin3xs6_z_x04_dec lin3x04_dec lin3xs6_z_w07_rowp lin3xs6_z_f55_rows lin3w24_slot lin3w24_tight lin3v18_second lin3e725_tag lin3e663_drift lin3e766_roll lin3e729_slots lin3e730_pass lin3e720_second lin3e695_low lin3e726_cap lin3h95_scale lin3x05_slot lin3x05_guard lin3e729_caller.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e38_lvl lin3e40_w4 lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e437_six lin3e554_source lin3e573_order lin3e570_row lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e716_iter lin3e786_switch lin3f27_link lin3ya4_late lin3ya4_ltwo.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt wideMarker horizonX initialUpper upperP lin3e594_prefix.passGaps tollL rearAfter savedCount.
Local Notation finalK k := (finalCall (rootDate k)).
Local Notation contact15 k := (lin3x05_guard.contact k<=15*4^Z.of_nat (upperP k))%Z.
Local Transparent savedCount.
Section Two.
Local Opaque finalCall.
Variables (n z:nat).
Local Notation k := (level n).
Local Notation d := (secondD k).
Local Notation r := (initialUpper k).
Local Notation x := (horizonX k).
Local Notation F0 := (finalK k).
Hypothesis Kz : k=z+7.
Hypothesis C16 : 16<=rootDate k.
Hypothesis M : rootDate k mod 4=3.
Hypothesis X15 : contact15 k.
Lemma l7 : 7<=k. Proof. clear -Kz. lia. Qed.
Lemma raised : lin3xu0_state.raisedOK k 0.
Proof. apply (lin3ya6_gone.raised_two k l7 M C16). pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(clear;lia)). clear -H X15. lia. Qed.
(* the unpaid row from S x, any slot *)
Theorem unpaid_late v : x+4<=F0 -> lin3f26_generic.row_guards d r (S x) (S x/2) (F0-x) -> lin3f56_lean.clearOK d r (S x) -> lin3f57_rear.shortKeep d r (S x) (F0-x) -> lin3w24_slot.slotOK (Pnx (upperP k)) v ->
 (forall U,secondOut k (S (rootDate k)) U=rowRuns d r (S x) (S (finalCall (S (rootDate k)))) v U) -> TwoLate n (21+botMg v)%Z (botFront FE v).
Proof.
 intros T4 Gd Cl Kp Sl Out. pose proof l7 as K. pose proof (lin3e725_tag.plain_second k K) as Pl. pose proof (lin3xu0_row.row_rapid k 0 K ltac:(clear -K;lia)) as Rp. change (lin3xu0_row.rD k 0) with d in Rp.
 assert (C12:12<=rootDate k) by (clear -C16;lia).
 pose proof (lin3x05_slot.final_next (rootDate k) C12 M) as Fn.
 assert (G0:Rewind k (S x) (F0-x) 0) by (apply (rewind_row k K);[clear;lia|clear -T4;lia|exact Gd]).
 assert (G1:Rewind k (S x) (S (F0-x)) (S F0)).
 { destruct raised as [Sv|Sp].
   - assert (W:0<wideMarker d r (S x+(F0-x))) by (replace (S x+(F0-x)) with (S F0) by (clear -T4;lia);exact (lin3xu0_state.saved_pos k 0 (S F0) K ltac:(clear -K;lia) ltac:(clear -T4;lia) Sv)).
     pose proof (keep_more d r (S x) (F0-x) (proj1 Pl) ltac:(clear -T4;lia) Kp W) as Kp1.
     pose proof (rewind_row k K (S x) (S (F0-x)) ltac:(clear;lia) ltac:(clear;lia) (guards_more d r (S x) (F0-x) Pl Rp ltac:(clear -T4;lia) Kp1 Gd)) as R.
     unfold Rewind in *. cbv zeta in *. intros w s Q L. apply (R w s Q). clear -L. lia.
   - destruct Kp as (_ & _ & _ & Fo & Mk & _). refine (late_gone k K (S x) (F0-x) 0 (S F0) _ _ _ _ _ G0 Fo Mk Cl Sp);clear -T4;lia. }
 apply (late_two n z (S x) v (S F0) Kz C12 M);[clear;lia|exact (le_n _)|clear -T4;lia|exact (le_n _)| |exact Sl|].
 - replace (S F0-S x) with (F0-x) by (clear;lia). exact G1.
 - intro U. rewrite Out,Fn. reflexivity.
Qed.
Theorem low_late : lin3x04_dec.lowDec k -> TwoLate n (21+botMg (lin3v18_second.spentFields k))%Z F1.
Proof.
 intro Ld. destruct (lin3xs6_z_x04_dec.low_guard_dec n z Kz Ld) as (G & Fr). pose proof Ld as (M4 & Tl & T4 & Wx & Cl & Kp).
 assert (T4':x+4<=F0) by (clear -T4;lia).
 assert (Ev:x mod 2=0) by (clear -M4;pose proof (Nat.div_mod x 4 ltac:(lia));pose proof (Nat.div_mod x 2 ltac:(lia));pose proof (Nat.mod_upper_bound x 2 ltac:(lia));lia).
 unfold lin3xs6_z_f55_rows.rowGuard2 in G. cbv zeta in G. destruct G as (_ & _ & _ & _ & _ & G6 & _ & _ & G9 & _). unfold rowFront in Fr. rewrite Nat.sub_succ in G6.
 assert (Ea:exists a,S F0-S x=S a) by (exists (F0-x-1);clear -T4;lia). destruct Ea as (a & Ea). rewrite Ea in G9,Fr. cbn [midFront] in G9,Fr.
 rewrite <-Fr. apply unpaid_late;[exact T4'|exact G6|exact Cl|exact Kp|left;exact G9|].
 intro U. exact (lin3v18_second.second_low_even k (S (rootDate k)) U Tl Ev).
Qed.
Theorem odd_late : lin3xt3_two.oddTwo k -> TwoLate n (21+botMg (lin3w36_row.crossOf d r x))%Z (if x mod 4 =? 1 then FV else F1).
Proof.
 intro O. destruct (lin3ya8_z_xt3_two.odd_row n z Kz O) as (i & Li & R & A & Rp & Ln & Mk & Hr & Du & Cl & Fund).
 destruct (lin3ya8_z_xt3_two.odd_guard n z Kz O FE) as (G & Fr). destruct O as (Tl & Od & Ok & T4 & Big & Pd & Ma & Mb). destruct (Ok Od) as (Cap & Lay).
 assert (X9:9<=x) by (clear -Big;lia). assert (J:S x<S F0) by (clear -T4;lia). assert (Last:0<wideMarker d r (S F0-1)) by (rewrite Nat.sub_succ,Nat.sub_0_r;exact Mb).
 assert (Keep:lin3f57_rear.shortKeep d r (S x) (S F0-S x) /\ lin3f26_generic.row_guards d r (S x) (S x/2) (S F0-S x) /\ savedCount d r (S x) (S x/2) (S F0-S x)=wideMarker d r (S F0-1)) by (eapply lin3w36_row.low_keep;eassumption). destruct Keep as (Kp & Gd & _). rewrite Nat.sub_succ in Kp,Gd.
 unfold rowFront in Fr. assert (Ea:exists a,S F0-S x=S a) by (exists (F0-x-1);clear -T4;lia). destruct Ea as (a & Ea).
 assert (Sl:lin3w24_slot.slotOK (Pnx (upperP k)) (lin3w36_row.crossOf d r x)).
 { destruct G as [G|G].
   - left. unfold lin3xs6_z_f55_rows.rowGuard2 in G. cbv zeta in G. destruct G as (_ & _ & _ & _ & _ & _ & _ & _ & G9 & _). rewrite Ea in G9. exact G9.
   - right. unfold lin3xs6_z_w07_rowp.rowGuardP in G. cbv zeta in G. destruct G as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G9 & _). exact G9. }
 rewrite Ea in Fr. cbn [midFront] in Fr. rewrite <-Fr. apply unpaid_late;[exact T4|exact Gd|exact Cl|exact Kp|exact Sl|].
 intro U. rewrite (lin3v18_second.second_low_odd k (S (rootDate k)) U Tl Od);[reflexivity| |exact Cap|].
 - rewrite (lin3x05_slot.final_next (rootDate k) ltac:(clear -C16;lia) M). clear -T4. lia.
 - intros _. exact (Lay ltac:(clear -T4;lia)).
Qed.
(* the paid row two with a full first turn *)
Theorem tight_late : secondToll k=true -> 5<=S (F0-x) -> lin3w24_tight.endsPaid k (rootDate k) -> 2*(8*k+64)<=x -> TwoLate n (21+botMg (lin3e729_caller.returnFields d r x))%Z (botFront FE (lin3e729_caller.returnFields d r x)).
Proof.
 intros Tl T5 (A & B & E) Bg. pose proof l7 as K. assert (C12:12<=rootDate k) by (clear -C16;lia). pose proof (lin3x05_slot.final_next (rootDate k) C12 M) as Fn.
 assert (G1:Rewind k x (S (S F0-x)) (S F0)).
 { destruct raised as [Sv|Sp].
   - pose proof (paid_layers k (S F0) K A B Sv ltac:(clear -T5;lia)) as Ly. cbv zeta in Ly. replace (S F0-x) with (S (F0-x)) in Ly|-* by (clear -T5;lia).
     pose proof (rewind_layers k K x (F0-x) (le_n _) Ly) as R. unfold Rewind in *. cbv zeta in *. intros w s Q L. apply (R w s Q). clear -L. lia.
   - pose proof (paid_layers k F0 K A B E ltac:(clear -T5;lia)) as Ly. cbv zeta in Ly. assert (Ea:exists a,F0-x=S a) by (exists (F0-x-1);clear -T5;lia). destruct Ea as (a & Ea). rewrite Ea in Ly.
     replace (S F0-x) with (S (S a)) by (clear -Ea;lia).
     destruct (lin3e726_cap.second_ready k K) as [V Rap]. assert (At:(lin3e9_unit.AP (dP d)<tollL (dP d))%Z) by exact (proj1 (proj2 (proj2 (proj2 (proj2 Rap))))).
     refine (late_gone k K x (S (S a)) 0 (S F0) (le_n _) _ _ _ _ (rewind_layers k K x a (le_n _) Ly) (proj1 (lin3e663_drift.reached_bar d r x (x/2) (le_n _) _)) (lin3e695_low.second_marks k x K (lin3e653_start.computed_second k K)) _ Sp);[clear -Ea T5 Bg B At;lia..|].
     exact (proj1 (lin3h95_scale.second_lean d r k x K (lin3xu0_row.row_size k 0 K ltac:(clear -K;lia)) (lin3xu0_row.row_lam k 0 K ltac:(clear -K;lia)) (lin3xu0_row.row_kap k 0 K ltac:(clear -K;lia)) (lin3e725_tag.plain_second k K) Rap Bg)). }
 apply (late_two n z x _ (S F0) Kz C12 M);[exact (le_n _)|clear;lia|clear -T5;lia|exact (le_n _)|exact G1|exact (lin3w24_tight.second_slot k K)|].
 intro U. unfold secondOut. rewrite Tl. unfold lin3e720_second.secondTail. cbv zeta. rewrite Fn. unfold rowRuns,lin3e766_roll.afterPasses. replace (S (S F0)-x) with (S (S F0-x)) by (clear -T5;lia).
 replace (savedCount d r x (x/2) (S (S F0-x))) with (wideMarker d r (S F0)) by (cbn [savedCount];f_equal;clear -T5;lia).
 unfold lin3e730_pass.rowBase,lin3e729_slots.oldSlots. reflexivity.
Qed.
End Two.
