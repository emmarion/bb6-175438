(* lin3ya8_z_xs4_reg: lin3xs4_reg over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3e20_zone lin3e223_place lin3e257_measured lin3e504_hist lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e699_guard lin3f27_link lin3w48_c_w12_level lin3ya0_z_xi2_face lin3ya0_z_xi2_num lin3xs4_parts lin3ya3_z_xs4_parts lin3ya3_z_xs4_product lin3xs4_roots lin3ya3_z_xs4_stop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3xe2_num lin3xs6_z_xe2_num lin3ya0_z_xe2_num lin3ya3_z_xe2_num.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xs4_reg lin3ya3_z_xs4_reg.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Notation bigT := lin3w48_c_w12_level.bigT.
Local Notation F1 := lin3f27_link.F1.
Definition zeroT2 (k z:nat) (X F U2:Z) (rows:list (Z*rkind)) : bool := let l:=List.map fst rows in let U3:=List.nth 0 l 0%Z in let U4:=List.nth 1 l 0%Z in
 let us:=List.skipn 2 l++tiesFrom (z-length (List.skipn 2 l)) (List.last l 0%Z) in
 frontT U4 us z &&& lin3ya0_z_xi2_num.zeroRowT k U2 (F+1)%Z X &&& lin3ya0_z_xi2_face.threeOK k U2 X &&& restF k z X U2 U3 U4 us.
Local Notation StopOK := lin3ya3_z_xs4_stop.StopOK.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation upperP := lin3e223_place.upperP.
Local Notation Pnx := lin3e20_zone.Pnx.
Local Notation RootLaw := lin3xs4_parts.RootLaw.
Local Notation RootLawB := lin3xs4_roots.RootLawB.
Local Notation RootOK := lin3ya3_z_xs4_product.RootOK.
Local Notation SecondLaw := lin3xs4_parts.SecondLaw.
Local Notation SecondOK := lin3ya3_z_xs4_parts.SecondOK.
Local Notation TailLaw := lin3xs4_parts.TailLaw.
Local Notation RestOK := lin3ya3_z_xs4_parts.RestOK.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation mark k := (lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (S (lastTurn k))).
End WidthS.
