(* lin3ya8_z_xu6_stop: lin3xu6_stop over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3e699_pin lin3f01_trail lin3h94_tail.
From L3 Require lin3e456_mar lin3i05_law lin3i08_pass.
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
From L3 Require Import lin3e705_end lin3f01_site lin3e136_foldv lin3e731_render lin3e699_guard lin3e712_rest lin3f15_child lin3e93_sweep.
From L3 Require Import lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3xs6_z_i08_pass lin3i03_meter lin3e731_render lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3xs6_z_v04_pass lin3e93_sweep.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e196_num lin3e227_relay lin3e257_measured lin3e395_band lin3e456_mar lin3e659_bound lin3e83_law lin3f27_link lin3i08_pass lin3v08_fold lin3v14_cross lin3v16_four lin3y03_num.
From L3 Require lin3ex4_pass.
From L3 Require lin3i08_pass lin3e395_band lin3e456_mar.
From L3 Require Import lin3xt6_core lin3ya3_z_xt6_core lin3xt6_route lin3ya3_z_xt6_route lin3ya8_z_xt6_route lin3xt6_three lin3ya3_z_xt6_three lin3ya8_z_xt6_three.
From L3 Require Import lin3xt6_reg lin3ya8_z_xt6_reg lin3xu6_route lin3ya8_z_xu6_route lin3xu6_exit lin3ya8_z_xu6_exit lin3xu6_reg lin3ya8_z_xu6_reg.
From L3 Require lin3ya3_z_xs4_stop lin3xm8_stop lin3v14_cross lin3v16_four lin3ex4_pass lin3e227_relay lin3i05_law lin3i16_three lin3y03_num.
From L3 Require Import lin3xu6_stop.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque previousGaps.
Local Open Scope nat_scope.
Local Notation uT := lin3v08_fold.uT.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation lowD := lin3e257_measured.lowD.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Notation mP n := (lin3i08_pass.startMeter (S n) (Fb1R (S n))).
Local Notation mF n := (lin3e395_band.initial_width (S n) (Fb1R (S n))).
Local Notation onePass := lin3ya3_z_xs4_stop.onePass.
Local Notation sizeP := lin3ex4_pass.sizeP.
Local Notation StopOK := lin3ya3_z_xs4_stop.StopOK.
Section Four_parts.
Variables (n0 z:nat).
Let n := S n0.
Let k := level n.
Let q := lastTurn k.
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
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
Definition onePart n z : Prop := exists M fr qe h,onePass n M fr qe /\ sizeP n z M fr qe h.
Theorem two_all n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> lin3xm8_stop.twoLeanP k -> onePart n z.
Proof.
 intros n k Kz Z1 P64 Mk (Stop & Hi).
 destruct (Z_lt_le_dec (15*1021*lin3e699_pin.measured k (lastTurn k)) (4*2^lin3e83_law.pK k)) as [Lo|Lo].
 - assert (Tw:twoLeanS k) by exact (conj Stop (conj Lo Hi)).
   destruct Mk as [M|M];[pose proof (two_lean_pinch n0 z Kz Z1 M Tw) as P|pose proof (two_lean_fold n0 z Kz Z1 M Tw) as P];do 4 eexists;exact P.
 - refine (lin3ya3_z_xs4_stop.stop_one n0 z lin3y03_num.Two Kz Z1 P64 _ _).
   + unfold lin3ex4_pass.stopR. fold n k. destruct Mk as [M|M];rewrite M;reflexivity.
   + exact (conj Stop (or_intror Lo)).
Qed.
Theorem four_all n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> fourLeanP k -> onePart n z.
Proof.
 intros n k Kz Z1 P64 Mk (Stop & Hi).
 destruct (Z_lt_le_dec (15*256*1021*1021*lin3e699_pin.measured k (lastTurn k)) (4*2^lin3e83_law.pK k)) as [Lo|Lo].
 - assert (Tw:fourLeanS k) by exact (conj Stop (conj Lo Hi)).
   destruct Mk as [M|M];[pose proof (four_lean_pinch n0 z Kz Z1 M Tw) as P|pose proof (four_lean_fold n0 z Kz Z1 M Tw) as P];do 4 eexists;exact P.
 - refine (lin3ya3_z_xs4_stop.stop_one n0 z lin3y03_num.Four Kz Z1 P64 _ _).
   + unfold lin3ex4_pass.stopR. fold n k. destruct Mk as [M|M];rewrite M;reflexivity.
   + refine (conj Stop (or_intror _)). fold n k. clear -Lo. lia.
Qed.
Theorem part_ok n z : onePart n z -> StopOK n z (S (lastTurn (level n))).
Proof. intros (M & fr & qe & h & P & Sz). exists M,fr,qe,h. exact (conj (or_introl (conj eq_refl P)) Sz). Qed.
