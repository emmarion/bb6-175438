(* lin3ya3_z_xu1_four: lin3xu1_four over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3ya3_z_xs4_four lin3ya3_z_exv_num lin3ya3_z_xs4_product lin3x05_cross lin3e20_zone lin3e223_place lin3e257_measured lin3e504_hist lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e699_guard lin3e786_switch lin3e83_law lin3f27_link lin3w11_rows lin3w23_marker lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3x05_cross lin3x05_guard lin3x05_pass lin3x05_shape lin3xo5_root lin3ya3_z_xs4_parts lin3ya3_z_xs4_product lin3xs4_roots lin3xs4_rows lin3ya3_z_xs4_stop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3xe2_num lin3xs6_z_xe2_num lin3ya0_z_xe2_num lin3ya3_z_xe2_num.
From L3 Require Import lin3xs4_reg lin3ya3_z_xs4_reg.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xu1_four.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Notation bigT := lin3w48_c_w12_level.bigT.
Local Notation F1 := lin3f27_link.F1.
Definition zeroT2M (k z:nat) (X F U2:Z) (rows:list (Z*rkind)) : bool := let l:=List.map fst rows in let U3:=List.nth 0 l 0%Z in let U4:=List.nth 1 l 0%Z in
 let us:=List.skipn 2 l++tiesFrom (z-length (List.skipn 2 l)) (List.last l 0%Z) in
 frontT U4 us z &&& lin3ya3_z_exv_num.zeroRowS k U2 (F+1)%Z X &&& restF k z X U2 U3 U4 us.
Definition occThreeM (k:nat) (X:Z) (r:rootKind) (C F U:Z) (kd:secKind) : bool :=
 (C mod 4=?3)%Z &&& (match kd with SPaid => true | _ => false end) &&& (match r with Low | Mid | High => true | _ => false end) &&& rootT k r C &&& secT k X F U SPaid.
Definition occM (one:bool) (k:nat) (X:Z) (r:rootKind) (C F U:Z) (kd:secKind) : bool := if (C mod 4=?1)%Z then occOne one k X r C F U kd else occThreeM k X r C F U kd.
Definition headM (one:bool) (k:nat) (X:Z) (r:rootKind) (C F U:Z) (kd:secKind) : bool := if plainR r then rootT k r C &&& secT k X F U kd else occM one k X r C F U kd.
Definition zeroPartM (k z:nat) (X F:Z) (t:ProdLevel) : bool := plainR (pR t) &&& rootT k (pR t) (pC t) &&& zeroT2M k z X F (fst (pTwo t)) (pRows t).
Definition partsM (n0 z:nat) (one:bool) (t:ProdLevel) : bool := let k:=level (S n0) in let X:=scaleT k in let F:=((pC t-12)/4)%Z in let U2:=fst (pTwo t) in let kd:=snd (pTwo t) in
 match kd with SZero => zeroPartM k z X F t | _ => headM one k X (pR t) (pC t) F U2 kd &&& tailT k z X U2 (secF U2 kd) (pRows t) end.
Local Notation StopOK := lin3ya3_z_xs4_stop.StopOK.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation upperP := lin3e223_place.upperP.
Local Notation Pnx := lin3e20_zone.Pnx.
Local Notation RootLaw := lin3ya3_z_xs4_parts.RootLaw.
Local Notation RootLawB := lin3xs4_roots.RootLawB.
Local Notation RootOK := lin3ya3_z_xs4_product.RootOK.
Local Notation SecondLaw := lin3ya3_z_xs4_parts.SecondLaw.
Local Notation SecondOK := lin3ya3_z_xs4_parts.SecondOK.
Local Notation TailLaw := lin3ya3_z_xs4_parts.TailLaw.
Local Notation RestOK := lin3ya3_z_xs4_parts.RestOK.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation mark k := (lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (S (lastTurn k))).
Section Three.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation X := (scaleT k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis P64 : (64<=lin3e83_law.pK k)%Z.
Hypothesis Big : 2*(8*k+64)<=C.
Lemma occ_contact r Cz : (match r with Low | Mid | High => true | _ => false end)=true -> rootT k r Cz=true -> C mod 4=3 -> lin3e786_switch.secondToll k=true -> (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z.
Proof.
 intros Pl Ro M Tl. assert (K:7<=k) by (clear - Kz;lia). destruct (root_ok k r Cz K Ro) as (_ & _ & RP). pose proof (lin3w23_marker.last_marker k K P64) as Mq.
 assert (O:lin3x05_cross.occRoot k).
 { destruct r;try discriminate Pl;cbn [rootP] in RP;cbv zeta in RP.
   - exact (lin3x05_shape.occ_root_low n z Kz M RP Tl Mq). - exact (lin3x05_shape.occ_root_middle n z Kz M RP Tl Mq). - exact (lin3xo5_root.occ_root_high n z Kz M RP Tl Mq). }
 destruct O as (_ & X4 & _). exact X4.
Qed.
Theorem sec_free r Cz F U : (match r with Low | Mid | High => true | _ => false end)=true -> rootT k r Cz=true -> Z.of_nat (finalK k)=F -> C mod 4=3 -> secT k X F U SPaid=true ->
 Z.of_nat (horizonX k)=U /\ lin3e786_switch.secondToll k=true /\ SecondLaw n0 (S C) (lin3x05_pass.secondOcc k) /\ SecondOK n0 z lin3f27_link.FE (lin3x05_pass.secondOcc k) (secF U SPaid).
Proof.
 intros Pl Ro EF M T. assert (K:7<=k) by (clear - Kz;lia). pose proof (scale_ok k) as EX. cbn [secT] in T. apply both in T. destruct T as (B & T). rewrite cut_e in T.
 pose proof (second_paid k X F U K EX EF B T) as W. destruct W as (V2 & S2 & _ & _ & _ & W).
 assert (Tl:lin3e786_switch.secondToll k=true).
 { destruct (lin3ya0_z_w48_c_w12_level.cut_facts k 0 (Z.to_nat U) (S (finalK k)) U (F+1)%Z X K EX ltac:(clear - V2;lia) ltac:(clear - EF;lia) T) as (h & Eh & S0 & H1 & _).
   exact (proj1 (proj2 (proj2 (lin3w11_rows.second_cut k h K S0 H1)))). }
 split;[exact V2|]. split;[exact Tl|]. split;[exact (lin3xs4_rows.second_law_three n0 z Kz Z1 S2 Tl)|].
 exact (lin3ya3_z_xs4_four.second_ok_occ n0 z Kz Z1 lin3f27_link.FE X F U ltac:(discriminate) ltac:(clear - Big;lia) M (occ_contact r Cz Pl Ro M Tl) EX EF V2 T B).
Qed.
End Three.
End WidthS.
