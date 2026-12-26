From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e437_six lin3e504_hist lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e696_law lin3e699_guard lin3e729_caller lin3e756_wide lin3e785_join lin3e83_law lin3ex4_all lin3ex4_kid lin3ex4_wide lin3f18_sweep lin3f27_link lin3i22_rear lin3r_rules lin3v05_end lin3v19_floor lin3v19_hbot lin3v23_chain lin3v23_low lin3v23_rows lin3w37_chain lin3w48_c_w14_facts lin3y03_gap lin3y03_kid lin3y03_level lin3y03_num.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3y03_gap lin3y03_level.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation pK := lin3e83_law.pK.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation childT := lin3w48_c_w14_facts.childT.
Local Notation childOutR := lin3v23_chain.childOutR.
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
From L3 Require Import lin3ex4_kid.
Theorem kidX_two (n0 z:nat) (r:RegLevel) (src:Q*tape) : let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> kidX n0 z r=true -> gR r=First -> (gC r mod 4=2)%Z -> paidRow (gW r)=true ->
 exists dst,src -[tm]->+ dst /\ childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (hhOf (gS r) q) (2*P+6) (cbOf (gS r) (PK k)) (resOf n) dst /\
  handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (hhOf (gS r) q) (2*P+6) (cbOf (gS r) (PK k)).
Proof.
 intros n k q P Start Nx H Rt Mz Pw. unfold kidX in H. cbv zeta in H.
 do 8 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Nat.eqb_eq in A5. apply Z.leb_le in A3,A4.
 destruct (reg_parts n0 z r A2) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & Pk & SP & RP & EX & EF & Rw & Fl).
 assert (K:7<=k) by (clear - Kz;subst k n;lia). assert (Zc:(Z.of_nat z<=1000000)%Z) by (clear - Zb0;lia). assert (C12:12<=rootDate k) by (clear - Big;subst k n;lia).
 unfold rootP in RP. cbv zeta in RP. rewrite Rt in RP,A0. cbn [isFirst] in A0. cbv iota in RP,A0.
 assert (RC:rootCase k (rootDate k)) by (left;exact RP).
 pose proof (gap_ok k (gC r) K Pk V A0) as Sg.
 assert (Mk:gS r=Lift -> 0<lastMark k (S q)) by (intro E;rewrite E in A;exact (lift_ok k (gQ r) K Pk VQ A)).
 destruct (stopX n z (gS r) Kz A5 Pk H SP Mk RC Sg) as (TD & Law & Stop).
 destruct (size_ok k (gS r) K) as (C0 & Hh).
 destruct (rows_std n0 z r Kz K Zc EX EF A1 Fl Pw Rw A3) as (S2 & St & SE & _ & EP & Rows).
 destruct (Rows lin3v23_rows.lowaS lin3v23_rows.lowbS (hhOf (gS r) q) (cbOf (gS r) (PK k)) (proj2 Hh)) as (fo & ws & yhi & RS).
 pose proof (mod_of n0 r 2 V Mz) as M.
 exact (lin3w37_chain.child_step_genX n0 z TD _ _ _ fo ws yhi src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3v19_hbot.child_root_twoH n _ K RP C12 M) St SE RS Start Nx).
Qed.
Theorem kidX_allW (n0 z:nat) (r:RegLevel) : level (S n0) mod 4=0 -> kidX n0 z r=true -> lin3ex4_wide.allW n0 z r=true.
Proof. intros M H. unfold lin3ex4_wide.allW. destruct (lin3ex4_wide.kidW n0 z r);[reflexivity|]. unfold lin3ex4_all.allT. rewrite (proj2 (Nat.eqb_eq _ _) M),H. reflexivity. Qed.
