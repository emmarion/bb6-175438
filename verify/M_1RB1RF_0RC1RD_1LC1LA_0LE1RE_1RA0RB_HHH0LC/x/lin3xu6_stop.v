From BusyCoq Require Individual62 TM.
From L3 Require lin3xp0_site lin3xp0_three.
From L3 Require lin3b2_rle lin3e136_foldv lin3e137_cnt lin3e20_zone lin3e220_choice lin3e221_loop lin3e223_place lin3e223_token lin3e35_kap lin3e368_origin lin3e36_res lin3e456_mar lin3e699_guard lin3e700_space lin3e705_end lin3e712_rest lin3e731_render lin3e787_stop lin3e91_chain lin3e93_sweep lin3f01_enter lin3f01_site lin3f15_child lin3i03_meter lin3i05_law lin3i08_pass lin3r_rules lin3v04_pass lin3v09_site lin3v16_threes lin3v21_three.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e712_rest lin3e137_cnt lin3e220_choice lin3e223_token lin3e223_place lin3e368_origin lin3e36_res lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop lin3f01_enter lin3e699_guard lin3f01_site lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e705_end lin3f01_site lin3e136_foldv lin3e731_render lin3e699_guard lin3e712_rest lin3f15_child lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque previousGaps.
From L3 Require Import lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3i03_meter lin3e731_render lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3e93_sweep.
Local Open Scope nat_scope.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_loop lin3e223_place lin3e227_relay lin3e257_measured lin3e35_kap lin3e395_band lin3e456_mar lin3e504_hist lin3e56_memo lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e707_token lin3e712_rest lin3e714_train lin3e715_saved lin3e72_ind lin3e787_stop lin3e83_law lin3e91_chain lin3e93_sweep lin3f01_guard lin3f01_site lin3f27_link lin3h97_link lin3i03_front lin3i03_meter lin3i08_pass lin3i08_root lin3i18_cap lin3i47_metfront lin3r_rules lin3v04_band lin3v04_pass lin3v05_end lin3v05_step lin3v06_coarse lin3v08_exit lin3v08_fold lin3v08_size lin3v09_site lin3v14_cross lin3v14_face lin3v14_pinchs lin3v14_twin lin3v15_faceg lin3v15_last lin3v15_turn lin3v16_cthree lin3v16_four lin3v16_modes lin3v21_cthree lin3v21_four lin3w23_marker lin3w24_room lin3w26_lean lin3w48_c_w16_fold lin3w48_c_w20_pinch30 lin3w48_c_w23_pinch1 lin3w48_c_w24_fold lin3x05_last lin3x05_merge lin3x05_pass lin3x05_site lin3y03_num.
From L3 Require lin3xp0_stop lin3xn0_fold lin3xq9_fold lin3e36_res lin3f01_enter lin3ex4_pass lin3w48_c_w16_fold lin3xp0_site lin3xp0_read lin3v21_cthree lin3v15_turn lin3e715_saved.
From L3 Require lin3xt6_core lin3xt6_route lin3xt6_three lin3xp0_three lin3xp0_threes lin3xp0_read lin3xp0_stop lin3xq9_fold lin3xq9_stop lin3i47_metfront lin3v04_pass lin3i08_pass lin3e395_band lin3e456_mar lin3xn0_fold lin3v21_cthree.
From L3 Require Import lin3xt6_core lin3xt6_route lin3xt6_three.
Local Notation uT := lin3v08_fold.uT.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation lowD := lin3e257_measured.lowD.
Local Open Scope nat_scope.
Local Transparent upperP.
From L3 Require Import lin3xt6_reg lin3xu6_route lin3xu6_exit lin3xu6_reg.
From L3 Require lin3xs4_stop lin3xm8_stop lin3v14_cross lin3v16_four lin3ex4_pass lin3e227_relay lin3e787_stop lin3i05_law lin3i16_three lin3y03_num lin3f01_guard.
Local Notation mP n := (lin3i08_pass.startMeter (S n) (Fb1R (S n))).
Local Notation mF n := (lin3e395_band.initial_width (S n) (Fb1R (S n))).
Local Notation onePass := lin3xs4_stop.onePass.
Local Notation sizeP := lin3ex4_pass.sizeP.
Local Notation StopOK := lin3xs4_stop.StopOK.
(* lin3xu6_stop: THE STOP PARTS, pinch and fold, level a variable.
   two_lean_fold (NEW), four_lean_pinch (NEW), two_lean_pinch and four_lean_fold (known: lin3xm8, lin3v21): lean head, 15/4 < R <= 60/13.
   two_all, four_all: the whole range up to 60/13 on either route (below 15/4 the old laws).  same_two_pinch: lin3xm8_stop.two_lean_stop with its own type. *)
Section Four_parts.
Variables (n0 z:nat).
Let n := S n0.
Let k := level n.
Let q := lastTurn k.
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Lemma k7 : 7<=k. Proof. clear -Kz. lia. Qed.
Lemma n4 : 4<=n. Proof. clear -Kz Z1. unfold k,level in Kz. lia. Qed.
Theorem two_lean_fold : k mod 4=3 -> twoLeanS k -> onePass n (mF n) lin3f27_link.FE (lin3v14_cross.qeCrossF n) /\ sizeP n z (mF n) lin3f27_link.FE (lin3v14_cross.qeCrossF n) (18+4*q+1).
Proof.
 intros M3 Tw. pose proof (lin3ex4_pass.cap_fold n0 z M3 n4) as Cap. fold n in Cap.
 assert (Sz:sizeP n z (mF n) lin3f27_link.FE (lin3v14_cross.qeCrossF n) (18+4*q+1)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 1 (2*PK k+7) 7);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3v14_cross.qeCrossF,lin3e227_relay.twoExtra;cbv zeta;rewrite ?Nat.add_1_r;fold k q;clear;lia. }
 split;[|exact Sz].
 destruct (lin3i16_three.three_left n M3) as (Ev & One).
 pose proof (two_pass_reg n z (route_even false n Ev One) (wF n) (reg_fold n Ev One)) as P. cbv zeta in P. fold k q in P.
 replace (deadW (route_even false n Ev One) (turnsLeft (S n) (19+4*q)) (S (3+2*(q+2)))-1) with (lin3v14_cross.qeCrossF n) in P.
 { exact (P Kz Tw Sz). }
 unfold deadW,route_even,lin3v14_cross.qeCrossF,lin3e227_relay.twoExtra,lin3h94_tail.tailSeedO. cbn [rt_w rt_x]. cbv zeta.
 change (lin3h94_tail.leftCountO false (S n)) with (leftCount (S n)). rewrite Ev,One. fold k q. replace (S (18+4*q)) with (19+4*q) by (clear;lia). clear. lia.
Qed.
Theorem two_lean_pinch : k mod 4=2 -> twoLeanS k -> onePass n (mP n) lin3f27_link.FE (lin3v14_cross.qeCrossP n) /\ sizeP n z (mP n) lin3f27_link.FE (lin3v14_cross.qeCrossP n) (18+4*q+1).
Proof.
 intros M2 Tw. pose proof (lin3ex4_pass.cap_pinch n0 z M2 n4) as Cap. fold n in Cap.
 pose proof (lin3ex4_pass.sweep_le n n4) as Sw. fold k in Sw.
 assert (Sz:sizeP n z (mP n) lin3f27_link.FE (lin3v14_cross.qeCrossP n) (18+4*q+1)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 1 (lin3e456_mar.sweep_size (S n)+2*PK k+6) 7);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3v14_cross.qeCrossP;cbv zeta;rewrite ?Nat.add_1_r;fold k q;try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
 split;[|exact Sz].
 destruct (lin3i05_law.two_left n M2) as (Ev & Two).
 pose proof (two_pass_reg n z (route_odd n Ev Two) (wP n) (reg_pinch n Ev Two)) as P. cbv zeta in P. fold k q in P.
 replace (deadW (route_odd n Ev Two) (turnsLeft (S n) (19+4*q)) (S (3+2*(q+2)))-1) with (lin3v14_cross.qeCrossP n) in P.
 { exact (P Kz Tw Sz). }
 unfold deadW,route_odd,lin3v14_cross.qeCrossP,lin3h94_tail.tailSeedO. cbn [rt_w rt_x]. cbv zeta.
 change (lin3h94_tail.leftCountO false (S n)) with (leftCount (S n)). rewrite Ev,Two. fold k q. replace (S (18+4*q)) with (19+4*q) by (clear;lia). clear. lia.
Qed.
Theorem four_lean_pinch : k mod 4=2 -> fourLeanS k -> onePass n (mP n) lin3f27_link.F1 (lin3v16_four.qeFourP n) /\ sizeP n z (mP n) lin3f27_link.F1 (lin3v16_four.qeFourP n) (18+4*q+3).
Proof.
 intros M2 Tw. pose proof (lin3ex4_pass.cap_pinch n0 z M2 n4) as Cap. fold n in Cap.
 pose proof (lin3ex4_pass.sweep_le n n4) as Sw. fold k in Sw.
 assert (Sz:sizeP n z (mP n) lin3f27_link.F1 (lin3v16_four.qeFourP n) (18+4*q+3)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 3 (lin3e456_mar.sweep_size (S n)+4*PK k+11) 9);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3v16_four.qeFourP,lin3v16_four.uFour;cbv zeta;fold k q;try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
 split;[|exact Sz].
 destruct (lin3i05_law.two_left n M2) as (Ev & Two).
 pose proof (four_pass_reg n z (route_odd n Ev Two) (wP n) (reg_pinch n Ev Two)) as P. cbv zeta in P. fold k q in P.
 replace (wordW (route_odd n Ev Two) (turnsLeft (S n) (21+4*q)) (S (S (3+2*(q+2))))) with (lin3v16_four.qeFourP n) in P.
 { exact (P Kz Tw Sz). }
 unfold wordW,route_odd,lin3v16_four.qeFourP,lin3v16_four.uFour,lin3h94_tail.tailSeedO. cbn [rt_w rt_x]. cbv zeta.
 change (lin3h94_tail.leftCountO false (S n)) with (leftCount (S n)). rewrite Ev,Two. fold k q. replace (18+4*q+3) with (21+4*q) by (clear;lia). clear. lia.
Qed.
Theorem four_lean_fold : k mod 4=3 -> fourLeanS k -> onePass n (mF n) lin3f27_link.F1 (lin3v16_four.qeFourF n) /\ sizeP n z (mF n) lin3f27_link.F1 (lin3v16_four.qeFourF n) (18+4*q+3).
Proof.
 intros M3 Tw. pose proof (lin3ex4_pass.cap_fold n0 z M3 n4) as Cap. fold n in Cap.
 assert (Sz:sizeP n z (mF n) lin3f27_link.F1 (lin3v16_four.qeFourF n) (18+4*q+3)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 3 (4*PK k+12) 9);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3v16_four.qeFourF,lin3v16_four.uFour;cbv zeta;fold k q;clear;lia. }
 split;[|exact Sz].
 destruct (lin3i16_three.three_left n M3) as (Ev & One).
 pose proof (four_pass_reg n z (route_even false n Ev One) (wF n) (reg_fold n Ev One)) as P. cbv zeta in P. fold k q in P.
 replace (wordW (route_even false n Ev One) (turnsLeft (S n) (21+4*q)) (S (S (3+2*(q+2))))) with (lin3v16_four.qeFourF n) in P.
 { exact (P Kz Tw Sz). }
 unfold wordW,route_even,lin3v16_four.qeFourF,lin3v16_four.uFour,lin3h94_tail.tailSeedO. cbn [rt_w rt_x]. cbv zeta.
 change (lin3h94_tail.leftCountO false (S n)) with (leftCount (S n)). rewrite Ev,One. fold k q. replace (18+4*q+3) with (21+4*q) by (clear;lia). clear. lia.
Qed.
End Four_parts.
(* the whole range up to R = 60/13: the lean law above 15/4, the old one below *)
Definition fourLeanP (k:nat) : Prop := let q:=lastTurn k in
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossFour /\ (13*2^lin3e83_law.pK k<=60*256*1021*1021*lin3e699_pin.measured k q)%Z.
Definition onePart n z : Prop := exists M fr qe h,onePass n M fr qe /\ sizeP n z M fr qe h.
Theorem two_all n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> lin3xm8_stop.twoLeanP k -> onePart n z.
Proof.
 intros n k Kz Z1 P64 Mk (Stop & Hi).
 destruct (Z_lt_le_dec (15*1021*lin3e699_pin.measured k (lastTurn k)) (4*2^lin3e83_law.pK k)) as [Lo|Lo].
 - assert (Tw:twoLeanS k) by exact (conj Stop (conj Lo Hi)).
   destruct Mk as [M|M];[pose proof (two_lean_pinch n0 z Kz Z1 M Tw) as P|pose proof (two_lean_fold n0 z Kz Z1 M Tw) as P];do 4 eexists;exact P.
 - refine (lin3xs4_stop.stop_one n0 z lin3y03_num.Two Kz Z1 P64 _ _).
   + unfold lin3ex4_pass.stopR. fold n k. destruct Mk as [M|M];rewrite M;reflexivity.
   + exact (conj Stop (or_intror Lo)).
Qed.
Theorem four_all n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> fourLeanP k -> onePart n z.
Proof.
 intros n k Kz Z1 P64 Mk (Stop & Hi).
 destruct (Z_lt_le_dec (15*256*1021*1021*lin3e699_pin.measured k (lastTurn k)) (4*2^lin3e83_law.pK k)) as [Lo|Lo].
 - assert (Tw:fourLeanS k) by exact (conj Stop (conj Lo Hi)).
   destruct Mk as [M|M];[pose proof (four_lean_pinch n0 z Kz Z1 M Tw) as P|pose proof (four_lean_fold n0 z Kz Z1 M Tw) as P];do 4 eexists;exact P.
 - refine (lin3xs4_stop.stop_one n0 z lin3y03_num.Four Kz Z1 P64 _ _).
   + unfold lin3ex4_pass.stopR. fold n k. destruct Mk as [M|M];rewrite M;reflexivity.
   + refine (conj Stop (or_intror _)). fold n k. clear -Lo. lia.
Qed.
(* as the product's part (any rear: ordinary, occupied, zero) *)
Theorem part_ok n z : onePart n z -> StopOK n z (S (lastTurn (level n))).
Proof. intros (M & fr & qe & h & P & Sz). exists M,fr,qe,h. exact (conj (or_introl (conj eq_refl P)) Sz). Qed.
Theorem part_both n z : onePart n z -> exists M fr qe h,lin3ex4_pass.both n M fr qe /\ sizeP n z M fr qe h.
Proof. intros (M & fr & qe & h & P & Sz). exists M,fr,qe,h. exact (conj (proj1 (lin3xs4_stop.one_both n M fr qe P)) Sz). Qed.
(* CONTROLS: the known laws from the one law, each with the type of the old theorem *)
Definition same_two_pinch : ltac:(let T := type of @lin3xm8_stop.two_lean_stop in exact T).
Proof. intros n0 z n k Kz Z1 P64 M Tw. exact (part_both n z (two_all n0 z Kz Z1 P64 (or_introl M) Tw)). Qed.
