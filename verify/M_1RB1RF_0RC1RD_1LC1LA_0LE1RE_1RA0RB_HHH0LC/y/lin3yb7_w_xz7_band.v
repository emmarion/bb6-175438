(* lin3yb7_w_xz7_band (stage lin3xz7): THE LINE'S ROW LAW FOR A MISSED ROW ON AN EVEN DATE BELOW 8.67 X, over lin3yb7_w_yb1_kindA.
   band_kind : lin3yb7_w_xz7_kind.slot_gives with the slot of lin3xz3_band (bandSlot, bandFront; floor f = lin3yb7_w_xz3_adic.floorR k i); the turn by band_turn, the price in adicAt by lin3yb7_w_xz5_adic.
   band_law  : row_miss, even date, 100 price < 867 X -> rowLaw n m b false i, for b = true too with marker 0 SPENT at the deadline: no strip, no thin window, no goneAt left.   No level theorem, no cap, no width. *)
From L3 Require lin3yb7_w_xz7_kind lin3yb7_w_xz7_high lin3xz3_band lin3yb7_w_xz3_adic lin3yb7_w_xz5_adic lin3yb7_w_xz5_price lin3xw4_visit lin3xw4_res lin3yb7_w_xy2_lean lin3xy9_clock lin3xu0_row lin3xu2_seed lin3yb7_w_yb1_kindA lin3yb1_kind lin3yb1_date lin3e9_unit lin3e573_order lin3e729_caller lin3exv_edge lin3e565_seed lin3x17_row lin3e318_three lin3e695_drop lin3e579_class lin3e39_inst lin3e38_lvl.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith ZArith Lia.
From L3 Require Import lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3b2_rle lin3e570_row lin3xy2_tape lin3yb7_w_xy2_rows.
Unset Nia Cache.
Unset Lia Cache.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Notation spentMark := lin3exv_edge.spentMark.
Local Notation rD := lin3xu0_row.rD.
Section One.
Variables (n i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q D0 pm:nat).
Local Notation ka := (level n).
Local Notation r := (xs 0).
Local Notation u := (thirdDate h+q).
Local Notation P := (dP d).
Local Notation y := (rowPrice d (xs 0) (thirdDate h+q)).
Local Notation f := (lin3yb7_w_xz3_adic.floorR (level n) i).
Hypothesis K : 9<=ka<=ka.
Hypothesis I : i+5<=ka.
Hypothesis El : dlam d=lin3e39_inst.lamT (S i).
Hypothesis Ek : dkap d=lin3e39_inst.kapT ka (S i).
Hypothesis Ep : dP d=lin3e38_lvl.PL ka (S (S i)).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Dh : dh d<=4*ka+20.
Hypothesis Mny : (4*dM d<=4^Z.of_nat (dP d))%Z.
Hypothesis Q : q<=3.
Hypothesis Rdy : lin3xy9_clock.readyAt ka (S i) u.
Hypothesis Far : lin3yb7_w_xz5_price.farAt ka i u.
Hypothesis U13 : 13<=u.
Hypothesis Zero : (valueAt d r (D0-1) 0<=AP (dP d))%Z.
Hypothesis Upm : S u<pm.
Hypothesis Pm : pm<=D0<=S pm.
Hypothesis Fh : dh d=dh (rD ka i).
Hypothesis Fc : dc d=dc (rD ka i).
Hypothesis Over : (AP P<y)%Z.
Hypothesis Lo : (100*y<867*4^Z.of_nat P)%Z.
Hypothesis Ev : u mod 2=0.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Let I4 : i+4<=ka. Proof. clear - I. lia. Qed.
Let Viab := lin3yb7_w_xy2_lean.Vi d W xs h q R.
Let Rg := lin3yb7_w_xy2_lean.RA d W xs h q R.
Let Plain := lin3yb7_w_xy2_lean.Pl n i d W xs h q K El Ek Ep R.
Let Marked := lin3yb7_w_xz7_kind.marked n i d W xs h q El R Co Dh Rdy.
Lemma window : lin3xu2_seed.windowed P (dh d) y.
Proof.
 pose proof (Marked u (u/2) (le_n _) (le_n _)) as X. change (valueAt d r u (u/2)) with y in X. rewrite Fh,Fc in X.
 pose proof (lin3xw4_res.row_windowed ka i y K7 I4 X) as H. rewrite <-Fh,(lin3xu0_row.row_size ka i K7 I4),<-Ep in H. exact H.
Qed.
Lemma in_band : lin3xz3_band.bandRow d r u (S i) f.
Proof.
 unfold lin3xz3_band.bandRow. cbv zeta. pose proof (lin3yb7_w_xy2_lean.scales n i d K I4 Ep Fh) as (H2 & _).
 split;[exact Rg|]. split;[exact Plain|]. split;[exact (lin3yb7_w_xy2_lean.Kp0 n i d K Ek)|]. split;[exact (lin3yb7_w_xz7_kind.ready n i d W xs h q El R Ra Li Co Dh Rdy (S u))|]. split;[pose proof U13 as U;clear - U;lia|].
 split;[exact (lin3yb7_w_xz7_kind.money d W xs h q R Mny Over)|]. split;[exact Over|]. split;[exact Lo|]. split;[|exact (lin3yb7_w_xy2_lean.early n i d W xs h q K El Ek Ep R)].
 split;[exact Ev|]. split;[exact H2|]. split;[unfold lin3yb7_w_xz3_adic.floorR;pose proof Dh as X;clear - X;lia|]. split;[exact window|].
 exact (lin3yb7_w_xz5_adic.deck_adicAt ka i d r K7 I (proj1 Viab) El Ek Ep u Far).
Qed.
Definition bandS : list run->list run := lin3xz3_band.bandSlot f d r u.
Lemma band_turns : turnsTo d r u bandS.
Proof.
 intros T z j G a b _ EF. unfold bandS,lin3xz3_band.bandSlot. pose proof (lin3yb7_w_xy2_lean.scales n i d K I4 Ep Fh) as (H2 & H3).
 destruct (lin3xz3_band.band_fee d r u (S i) f in_band) as (js & g & b' & F & Fee). rewrite EF in F. injection F as -> -> -> ->. rewrite EF.
 exact (lin3xw4_visit.deep_turn d r u Viab Ra ltac:(pose proof U13 as U;clear - U;lia) ltac:(clear - H2 H3;lia) (lin3xz3_band.land d r u (S i) f in_band) _ js g b' T (lin3xz3_band.band_turn d r u (S i) f in_band) Fee).
Qed.
Theorem band_kind : lin3yb7_w_xy2_lean.leanGives d xs h q D0 pm bandS (lin3xz3_band.bandFront P y u) ((valueAt d r D0 0<=AP P)%Z \/ spentMark d r D0).
Proof.
 apply (lin3yb7_w_xz7_kind.slot_gives n i d W xs h q D0 pm K I El Ek Ep R Ra Li Co Dh Mny Q Rdy U13 Zero Upm Pm Over);[exact band_turns| |].
 - intros mg R0 R1. exact (lin3xz3_band.band_slot d r u (S i) f in_band mg R0 R1).
 - intros m Hm Mk. exact (lin3xz3_band.band_layers d r u (S i) f in_band m Hm Mk).
Qed.
End One.
Local Notation lU := lin3yb1_date.lU.
Local Notation lP := lin3yb1_date.lP.
Local Notation lSz := lin3yb1_date.lSz.
Theorem band_law n m b i : i+5<=level n -> lin3yb7_w_xz7_high.topAt (level n) m -> lin3yb7_w_xz7_high.farRow (level n) m i -> lin3yb1_kind.row_miss (level n) m i -> lU (level n) m i mod 2=0 ->
 (100*lP (level n) i (lU (level n) m i)<867*4^Z.of_nat (lSz (level n) i))%Z -> lin3yb7_w_yb1_kindA.rowLaw n m b false i.
Proof.
 intros I5 Tp Fr (_ & Ov & _) Ev Lo. apply lin3yb7_w_xz7_high.row_kind;[exact I5|exact Tp|exact Fr|].
 intros d W xs h q D pm ka u Eu _ K I El Ek Ep R Ra Li Co Dh Mny Q Rd Fa U13 Zero Upm Pm Fh Fc Pr Sz. subst ka. rewrite <-Pr,<-Sz in Ov,Lo. rewrite <-Eu in Ev.
 do 2 eexists. exact (band_kind n i d W xs h q D pm K I El Ek Ep R Ra Li Co Dh Mny Q Rd Fa U13 Zero Upm Pm Fh Fc Ov Lo Ev).
Qed.
