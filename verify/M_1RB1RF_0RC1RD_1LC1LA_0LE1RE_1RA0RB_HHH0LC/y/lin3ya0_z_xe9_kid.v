(* lin3ya0_z_xe9_kid: lin3xe9_kid, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xe9_reg lin3ya0_z_xe9_reg lin3xe9_child lin3xe9_pass lin3xs6_z_xe9_pass lin3x92_level lin3ya0_z_x92_level lin3x92_cap lin3x01_last lin3xs6_z_x01_last lin3ex4_head lin3xs6_z_ex4_head lin3x04_heads lin3xs6_z_x04_heads lin3x04_dec lin3xs6_z_x04_dec lin3x52_root lin3xs6_z_x52_root lin3w41_head lin3xs6_z_w41_head lin3w37_chain lin3xs6_z_w37_chain lin3w37_stop lin3xs6_z_w37_stop lin3v23_unpaid lin3xs6_z_v23_unpaid lin3v23_rows lin3xs6_z_v23_rows lin3v23_head lin3xs6_z_v23_head lin3v19_hbot lin3xs6_z_v19_hbot lin3v15_empty lin3xs6_z_v15_empty lin3v18_second lin3x04_step lin3xs6_z_x04_step lin3e27_geo lin3i20_start lin3e699_pin lin3e41_tow lin3ex4_wide lin3ya0_z_ex4_wide lin3b2_rle lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e437_six lin3e504_hist lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e696_law lin3e699_guard lin3e729_caller lin3e756_wide lin3e785_join lin3e83_law lin3ex4_all lin3ya0_z_ex4_all lin3ex4_kid lin3ya0_z_ex4_kid lin3ex4_ohead lin3xs6_z_ex4_ohead lin3ex4_ostep lin3xs6_z_ex4_ostep lin3ex4_ostop lin3xs6_z_ex4_ostop lin3f18_sweep lin3f27_link lin3xs6_z_f27_link lin3i22_rear lin3r_rules lin3v05_end lin3v19_floor lin3v23_chain lin3xs6_z_v23_chain lin3v23_head lin3xs6_z_v23_head lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3w22_mid lin3w41_band lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w14_facts lin3ya0_z_w48_c_w14_facts lin3w48_c_w37_level lin3ya0_z_w48_c_w37_level lin3w48_c_w41_level lin3ya0_z_w48_c_w41_level lin3w48_fast lin3ya0_z_w48_fast lin3x05_case lin3x05_guard lin3xs6_z_x05_guard lin3x05_site lin3x32_frame lin3xs6_z_x32_frame lin3y03_gap lin3ya0_z_y03_gap lin3y03_kid lin3ya0_z_y03_kid lin3y03_level lin3ya0_z_y03_level lin3y03_num lin3ya0_z_y03_num.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3ya0_z_y03_num lin3y03_gap lin3ya0_z_y03_gap lin3y03_level lin3ya0_z_y03_level lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3ex4_kid lin3ya0_z_ex4_kid.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xe9_kid.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation pK := lin3e83_law.pK.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation childT := lin3w48_c_w14_facts.childT.
Local Notation childOutR := lin3xs6_z_v23_chain.childOutR.
Local Notation handOKR := lin3v23_low.handOKR.
Local Notation resOf := lin3v19_floor.resOf.
Local Notation upperP := lin3e223_place.upperP.
Local Notation secondD := lin3e437_six.secondD.
Local Notation initialUpper := lin3e554_source.initialUpper.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation botMg := lin3f27_link.botMg.
Local Notation botFront := lin3f27_link.botFront.
Local Notation rootFirst := lin3e695_law.rootFirst.
Local Notation rootCase := lin3e696_law.rootCase.
Local Notation seedGap := lin3f18_sweep.seedGap.
Local Notation tailRel := (list lin3b2_rle.run->nat->nat->nat->N->list lin3b2_rle.run->Prop).
Local Notation vK k := (lin3e729_caller.returnFields (secondD k) (initialUpper k) (horizonX k)).
Local Notation lastMark k u := (wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) u).
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Notation entryPrices k z := (lin3e785_join.entryPrices k z lin3e756_wide.Inner).
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
Lemma toll_ok k Q : 7<=k -> (1<=Q)%Z -> Z.of_nat (lastTurn k)=Q -> lin3ya0_z_x92_level.tollT k Q=true ->
 (lin3e27_geo.lam2*lin3e27_geo.lam2*2^37*2^pK k<=3*lin3i20_start.cL20*4096*lin3e699_pin.measured k (lastTurn k))%Z.
Proof.
 intros K Q1 V H. unfold lin3ya0_z_x92_level.tollT in H. apply (ge_ok k Q K Q1) in H;[|vm_compute;discriminate|vm_compute;discriminate].
 rewrite <-V,Nat2Z.id in H. exact H.
Qed.
Definition exitOf (n0 z:nat) (dst:Q*tape) : Prop := if Nat.eqb (level (S n0) mod 4) 0 then lin3xs6_z_x32_frame.lineEntry (S n0) z dst else nextAt (S n0) (S z) false (Wk (S (S n0)) (S z)) dst.
End WidthS.
