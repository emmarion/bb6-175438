(* lin3xy6_law, by hand (stage lin3xy6; after lin3xx7_law.law_low): THE SPENT ROW AT A HIGH PRICE, FOR BOTH REGISTERS, WITH NO BOUND ON THE DATE BUT 13.
   slot0   : a slot that the CHILD's register reads (head digit 0, step StepOKL), any margin: the twin of lin3xx7_law.slotRead (digit 1, StepM).
   low_law : even date, price at most AP, 15 A > 352 X: the row is a law (lin3xx7_law.LawF: the visit, and the reading of pinch and fold), and the child reads the same slot at EVERY margin.
             lin3xx7_law.law_low is the first half, under lin3xw4_row.rowDate; here the premises are the date >= 13 and the marker before the deadline.
   No level cap, no width, no test. *)
From L3 Require lin3xx7_law lin3xx7_read lin3ya2_lean lin3xs6_z_f27_link lin3f79_base lin3xu3_core lin3f23_bottom lin3e93_sweep lin3xs6_z_e714_reserve lin3e105_skel.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xx7_strip lin3xx7_link lin3xw4_visit lin3xw4_link lin3xw4_read lin3xw4_row lin3xw4b_link lin3xw4b_read lin3xw4b_row lin3xv9_deep lin3xu9_cast lin3xy0_read lin3xy0_link lin3xy0_row lin3xv4_link lin3e594_prefix lin3e725_tag lin3v13_scan lin3e716_iter lin3e716_turn lin3x92_cap lin3f56_lean lin3h97_row lin3exv_edge lin3e663_drift lin3e766_roll lin3xs6_z_f10_guard lin3xs6_z_i42_link lin3i03_meter lin3ya8_z_xu3_core lin3ya8_z_xv4_link lin3e666_tail lin3e674_clock lin3e729_caller lin3w11_rows lin3h78_wide lin3e305_room lin3i12_fee lin3e714_train lin3xu2_row lin3xu2_core lin3xu2_seed lin3e772_index lin3e774_residue lin3xw4_res lin3f27_link lin3e20_zone.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e41_tow lin3e20_zone lin3e570_row lin3e227_upper lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind lin3xv6_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation AP := lin3e9_unit.AP.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation afterPasses := lin3e766_roll.afterPasses.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation walkB := lin3ya8_z_xv4_link.walkB.
Local Notation StepM := lin3i03_meter.StepM.
Local Notation stateG := lin3xs6_z_i42_link.stateG.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation frontX := lin3ya8_z_xu3_core.frontX.
Local Notation scale := lin3e774_residue.scale.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Opaque tollL AP valueAt wideMarker rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Local Notation frontAt := lin3xs6_z_f27_link.frontAt.
Local Notation LawF := lin3xx7_law.LawF.
Local Notation lawRow := lin3xx7_law.lawRow.
Local Notation slotRead := lin3xx7_law.slotRead.
Definition slot0 (gr Rm P:nat) mg f (S0:list run->list run) : Prop := forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+Rm<=limit P ->
 lin3xs6_z_e714_reserve.margin mg (lin3e93_sweep.p4 P) lin3e93_sweep.KE 0 y 3 s ->
 exists o l e,lin3f79_base.StepOKL s o l e /\ frontAt (mg+1) (Pnx P) f (y+gr) e /\ forall R,den (S0 R) 0inf=o (den R 0inf).
Section Row.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Local Notation y := (price k j).
Local Notation X := (4^Z.of_nat (dP (rD k j)))%Z.
Hypothesis U13 : 13<=u.
Hypothesis Jm : S u<m.
Hypothesis Last : 0<wideMarker d r (m-1).
Hypothesis Ev : u mod 2=0.
Local Notation slotOf back := (lin3xw4_visit.deepSlot back d (rowPrice d r u) (lin3e729_caller.returnFields d r u)).
(* lin3xx7_law.law_from without rowDate *)
Theorem law_from13 (S0:list run->list run) f : (y<tollL P)%Z ->
 (forall A R z c,lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (rowIn d r) m A -> A R u z c -> lin3e729_caller.returnedRow d r u z [] -> exists dst,c -[tm]->* dst /\ A (lawRow k j m S0 R) m [] dst) ->
 (forall m',S u<m' -> 0<wideMarker d r (m'-1) -> forall mg fr lo hi,rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r u m'+4<=limit P -> walkB mg P (fr,3) (f,3) lo hi (rowGrow d r u m') 1 (lawRow k j m' S0)) ->
 lin3v13_scan.guardsV d r (S u) (u/2) (m-S u) -> slotRead P (10+Z.of_nat j) f S0 -> LawF k j S0 f.
Proof.
 intros Tl Vs Wk Gd Rd. destruct (rok j) as (R0 & R1).
 split;[exact Jm|]. split;[exact U13|]. split;[exact Tl|]. split;[exact Vs|]. intros b fr lo hi Rs Lo Hi.
 destruct b;[|exact (Wk m Jm Last _ fr lo hi R0 R1 Lo Hi)].
 destruct (Rs eq_refl) as ([Sv|Sp] & Nf);[exact (Wk (S m) ltac:(lia) (lim_pos k j true K J ltac:(lia) Last (fun _=>Sv)) _ fr lo hi R0 R1 Lo Hi)|].
 destruct (lin3xu0_row.row_ready k j K J ltac:(lia)) as (_ & _ & Rp & _ & Li & _).
 exact (lin3xx7_law.gone_gen d r u m (proj1 (proj1 (lin3xu0_row.row_reg k j K J))) (lin3xu0_row.row_plain k j K J) Rp Li ltac:(lia) Jm (lin3ya2_lean.row_clear k j (S u) K J ltac:(lia) ltac:(lia)) Gd Sp
  (lin3xy0_row.two_before k j K J ltac:(lia) Sp) (lin3xx7_law.digit_last k j K J Ev Jm U13) (lin3xy0_row.toll_pos k j K J) S0 f _ fr lo hi Rd R0 R1 Nf Lo Hi).
Qed.
Theorem low_law : (y<=AP P)%Z -> (352*X<15*chargeAt P y)%Z -> lin3xx7_law.lowRoom k j -> exists S0,LawF k j S0 (lin3xw4_link.deepFront u) /\ forall mg,rOK mg -> rOK (mg+1) -> exists gr,gr<=4*P+13 /\ slot0 gr (4*P+13) P mg (lin3xw4_link.deepFront u) S0.
Proof.
 intros Cap Lo Rm. set (n:=if Z.leb (15*chargeAt P y) (472*X) then 0 else 1) in *.
 pose proof (lin3xu0_row.row_reg k j K J) as RA. pose proof (proj1 RA) as Rs0. pose proof (proj1 Rs0) as Big.
 pose proof (lin3h78_wide.ap_form _ Rs0) as Ap. pose proof (lin3w11_rows.size_pow _ Big) as Sp. assert (X0:(0<X)%Z) by (apply Z.pow_pos_nonneg;lia).
 assert (On:lin3xu2_core.onStrip P n y).
 { assert (E1:(scale P=4*scale (P-1))%Z) by (rewrite <-lin3e774_residue.scaleS;f_equal;lia).
   unfold n,lin3xu2_core.onStrip,lin3e775_seed.lowStart in *. unfold chargeAt in *. cbn [lin3xu2_seed.raise]. replace (S (P-1)) with P by lia. rewrite !lin3e774_residue.scaleS. change X with (scale P) in *.
   destruct (Z.leb_spec (15*(12*Z.of_nat P+16+4*y)) (472*scale P));cbn [lin3xu2_seed.raise];rewrite ?lin3e774_residue.scaleS;replace (S (P-1)) with P by lia;lia. }
 destruct (lin3xw4_row.row_scale k j K J) as (H2 & H3).
 assert (Pn:n<=P/2 /\ P/2<=P) by (assert (1<=P/2) by (apply Nat.div_le_lower_bound;lia);assert (P/2<=P) by (apply Nat.Div0.div_le_upper_bound;lia);unfold n;destruct (Z.leb _ _);lia).
 assert (Date:forall m',S u<m' -> 0<wideMarker d r (m'-1) -> lin3xx7_link.lowDate d r u m' (S j) n).
 { intros m' Jm' Last'. pose proof (lin3xu0_row.row_ready k j K J ltac:(lia)) as Rd.
   unfold lin3xx7_link.lowDate. cbv zeta. change (rowPrice d r u) with y.
   split;[exact RA|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[rewrite (lin3xu0_row.row_kap k j K J);exact (lin3e305_room.kap_all k (S j) ltac:(lia))|].
   split;[intros _;exact Rd|]. split;[lia|]. split;[lia|].
   unfold chargeAt in Lo.
   split;[refine (lin3xu0_row.over_quarter k j _ K J _);lia|]. split;[lia|]. split;[lia|]. split.
   - split;[exact Ev|]. split;[exact Cap|]. split;[exact (conj On Rm)|]. split;[exact H2|]. split;[unfold n;destruct (Z.leb _ _);lia|]. split;[lia|].
     apply (lin3xw4_res.row_windowed k j y K J). destruct Rd as (_ & _ & _ & _ & _ & Mk). exact (Mk u (u/2) (le_n _) (le_n _)).
   - split;[exact Last'|]. split;[intros a A;exact (lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j K J) A)|]. exact (lin3ya2_lean.row_clear k j (S u) K J ltac:(lia) ltac:(lia)). }
 pose proof (Date m Jm Last) as H.
 exists (slotOf (fun P=>lin3xu2_row.cascadeBack P n)).
 pose proof (lin3xx7_link.slot_deep d r u m (S j) n H) as Sd. pose proof (lin3xx7_link.low_slot d r u m (S j) n H) as Hs. pose proof (lin3xx7_link.row_mod d r u m (S j) n H) as X3.
 pose proof (lin3xx7_link.old_intact d r u m (S j) n H) as Old.
 pose proof H as (_ & Pl & _ & Rdy & _ & _ & Q & Yp & _ & (_ & _ & _ & _ & N1 & N2 & W) & _). destruct (Rdy ltac:(lia)) as (V & L & Rp & Du & Li & Mk).
 destruct Sd as (js & g & b & F & Fee & Dr & Ff).
 split.
 { apply law_from13.
 - exact (Z.le_lt_trans _ _ _ Cap (lin3xy0_row.toll_ap k j K J)).
 - intros A R z c Fl Wk St Rt.
   apply (lin3xx7_strip.deep_visit (fun P=>lin3xu2_row.cascadeBack P n) A d r (S j) u m R z c Fl Wk ltac:(lia) Rdy Q ltac:(lia) Cap Ev ltac:(lia));[|rewrite F;exact Fee|exact St|exact Rt].
   exact (lin3xx7_strip.low_walk d r u V Rp Du Old ltac:(lia) ltac:(lia) Cap H2 n N1 W On).
 - intros m' Dm Dl mg fr lo hi R0 R1 Q1 Q2. exact (lin3xx7_link.low_walk_row d r u m' (S j) n (Date m' Dm Dl) mg fr lo hi R0 R1 Q1 Q2).
 - exact (lin3xx7_link.layers d r u m (S j) n H).
 - destruct (rok j) as (R0 & R1). exists (lin3xw4_read.growD P b). split;[unfold lin3xw4_read.growD;destruct b;lia|]. split;[unfold lin3xw4_read.growD;destruct b;lia|].
   intros q s Q1 Q2 Fr. unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F,<-Ff.
   exact (lin3xx7_read.read_slot P (dh d) n y (proj1 RA) (proj1 (proj2 RA)) (proj1 (proj2 Pl)) X3 H2 N1 N2 W (Z.lt_le_incl _ _ Yp) Cap Hs On _ g b q s R0 R1 Dr Q1 Q2 Fr). }
 { intros mg R0 R1. pose proof (lin3xw4_row.row_scale k j K J) as _. unfold lin3xw4_visit.deepSlot. rewrite F,<-Ff. destruct Dr as (Gu & Rm').
   assert (Lr:forall r0,r0<4 -> lin3xx7_read.roomFor P n y g r0 -> forall q s,Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+(4*P+13)<=limit P -> lin3xs6_z_e714_reserve.margin mg (lin3e93_sweep.p4 P) lin3e93_sweep.KE 0 q 3 s ->
     exists o l e,lin3xu3_core.StepX 0 s o l e /\ lin3xs6_z_e714_reserve.margin (mg+1) (lin3e93_sweep.p4 (Pnx P)) lin3e93_sweep.K1 (1-0) (q+2*P+6+0) r0 e /\ forall R,den (lin3xu2_row.cascadeBack P n y g R) 0inf=o (den R 0inf)).
   { intros r0 R4 Rf q s Q1 Q2 M. exact (lin3xx7_read.low_read P (dh d) n y (proj1 RA) (proj1 (proj2 RA)) (proj1 (proj2 Pl)) X3 H2 N1 N2 W (Z.lt_le_incl _ _ Yp) Cap Hs On 0 mg g r0 q s ltac:(lia) R4 Gu Rf R0 R1 Q1 ltac:(lia) (or_introl M)). }
   destruct b as [gf|].
   + destruct Rm' as (Rm1 & Pb & Rb). exists (4*P+13). split;[lia|]. intros q s Q1 Q2 M. destruct (Lr 1 ltac:(lia) Rm1 q s Q1 Q2 M) as (o1 & l1 & e1 & S1 & M1 & D1).
     pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
     destruct (lin3ya8_z_xu3_core.lone_word (mg+1) P 1 (q+2*P+6+0) e1 gf ltac:(lia) ltac:(unfold lin3xs6_z_f10_guard.rOK in R1;lia) ltac:(lia) (proj1 (proj2 Pl)) (proj1 (proj2 RA)) ltac:(unfold Pnx in Q1;lia) ltac:(lia) Pb Rb M1) as (e & It & End).
     do 2 eexists. exists e. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ S1 (lin3f79_base.vitemVC_okL _ _ _ It))|]. split.
     * replace (q+(4*P+13)) with (q+2*P+6+0+1+(2*P+3)+3) by lia. exact End.
     * intro R. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
   + exists (2*P+6). split;[lia|]. intros q s Q1 Q2 M. destruct (Lr 3 ltac:(lia) Rm' q s Q1 Q2 M) as (o1 & l1 & e1 & S1 & M1 & D1).
     exists o1,l1,e1. split;[exact S1|]. split;[replace (q+(2*P+6)) with (q+2*P+6+0) by lia;exact M1|exact D1]. }
Qed.
End Row.
