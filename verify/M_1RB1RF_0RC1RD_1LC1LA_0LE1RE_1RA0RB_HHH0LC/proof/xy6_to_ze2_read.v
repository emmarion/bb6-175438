(* 3 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e105_to_e107_skel e110_to_h08_path e111_to_e612_bound e12_to_e17_bval e17_to_f74_low e184_to_e227_upper
 e202_to_i05_turn e20_to_ex5_tie e239_to_e506_start e259_to_i38_budget e26_to_e485_digits e27_to_xv8_fall e305_to_e311_small e318_to_e675_turn
 e331_pack_to_pack e343_to_e695_law e38_to_e772_index e39_to_w08_pow e445_to_i49_final e448_to_f23_slots e51_to_e93_frz e650_to_xv4_visit
 e674_to_i47_put e697_to_h22_four e708_to_x04_series e714_to_x04_gap e724_to_f80_f23_bottom e725_space_to_space e734_to_x03_tape e736_to_x05_slot
 e741_to_v11_wordall e766_to_xt2_walk e774_to_xf2_cut e775_law_to_law e775_to_xu2_fall e84_to_e714_step exi_to_exk_root exv_to_exv_rows
 exv_to_xy0_read exv_to_yb1_paid f14_to_v16_word f17_to_h93_rows f56_to_xe5_cut i03_to_zf0_contact w14_to_xf5_mark x11_to_xx1_num xd0_to_zg_restnum
 xf1_to_xz3_deep xi2_to_xu0_walk xs7_to_xw4_visit xv4_to_ya4_high0 xv7_to_ya4_miss1 xv9_to_xw4b_read xx3_to_xz3_train xz1_to_zg_row.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xy6_law.
(* The spent row at a high price, for both registers; the only bound asked of the date is 13.
   slot0 : a slot that the child's register reads (head digit 0, step StepOKL), at any margin; lin3xx7_law.slotRead is the same for head digit 1 (StepM).
   low_law : at an even date, a price at most AP and 15 A > 352 X, the row is a law (lin3xx7_law.LawF: the visit, and the reading of pinch and fold), and
   the child reads the same slot at every margin. *)
Import lin3r_rules lin3b2_rle lin3e41_tow lin3e20_zone lin3e570_row lin3e227_upper lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind
 lin3xv6_link.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation AP := lin3e9_unit.AP.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation walkB := lin3xv4_link.walkB.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation scale := lin3e774_residue.scale.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation frontAt := lin3f27_link.frontAt.
Local Notation LawF := lin3xx7_law.LawF.
Local Notation lawRow := lin3xx7_law.lawRow.
Local Notation slotRead := lin3xx7_law.slotRead.
Local Opaque tollL lin3e9_unit.AP valueAt wideMarker rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Definition slot0 (gr Rm P:nat) mg f (S0:list run->list run) : Prop := forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+Rm<=limit P ->
 lin3e714_reserve.margin mg (lin3e93_sweep.p4 P) lin3e93_sweep.KE 0 y 3 s ->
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
(* The visit and the reading of the slot give a row law, from the date 13 on. *)
Theorem law_from13 (S0:list run->list run) f : (y<tollL P)%Z ->
 (forall A R z c,lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (rowIn d r) m A -> A R u z c -> lin3e729_caller.returnedRow d r u z [] -> exists dst,c -[tm]->* dst /\ A (lawRow k j m S0 R) m [] dst) ->
 (forall m',S u<m' -> 0<wideMarker d r (m'-1) -> forall mg fr lo hi,rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r u m'+4<=limit P -> walkB mg P (fr,3) (f,3) lo hi (rowGrow d r u m') 1 (lawRow k j m' S0)) ->
 lin3v13_scan.guardsV d r (S u) (u/2) (m-S u) -> slotRead P (10+Z.of_nat j) f S0 -> LawF k j S0 f.
Proof.
 intros Tl Vs Wk Gd Rd. destruct (rok j) as (R0 & R1).
 split;[exact Jm|]. split;[exact U13|]. split;[exact Tl|]. split;[exact Vs|]. intros b fr lo hi Rs Lo Hi.
 destruct b;[|exact (Wk m Jm Last _ fr lo hi R0 R1 Lo Hi)].
 destruct (Rs eq_refl) as ([Sv|Sp] & Nf);[exact (Wk (S m) ltac:(lia) (lim_pos k j true (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) Last (fun _=>Sv)) _ fr lo hi R0 R1 Lo Hi)|].
 destruct (lin3xu0_row.row_ready k j (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia)) as (_ & _ & Rp & _ & Li & _).
 exact (lin3xx7_law.gone_gen d r u m (proj1 (proj1 (lin3xu0_row.row_reg k j (PeanoNat.Nat.lt_le_incl _ _ K) J))) (lin3xu0_row.row_plain k j (PeanoNat.Nat.lt_le_incl _ _ K) J) Rp Li ltac:(lia) Jm (lin3ya2_lean.row_clear k j (S u) (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) ltac:(lia)) Gd Sp
  (lin3xy0_row.two_before k j (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) Sp) (lin3xx7_law.digit_last k j (PeanoNat.Nat.lt_le_incl _ _ K) J Ev Jm U13) (lin3xy0_row.toll_pos k j (PeanoNat.Nat.lt_le_incl _ _ K) J) S0 f _ fr lo hi Rd R0 R1 Nf Lo Hi).
Qed.
Theorem low_law : (y<=AP P)%Z -> (352*X<15*chargeAt P y)%Z -> lin3xx7_law.lowRoom k j -> exists S0,LawF k j S0 (lin3xw4_link.deepFront u) /\ forall mg,rOK mg -> rOK (mg+1) -> exists gr,gr<=4*P+13 /\ slot0 gr (4*P+13) P mg (lin3xw4_link.deepFront u) S0.
Proof.
 intros Cap Lo Rm. set (n:=if Z.leb (15*chargeAt P y) (472*X) then 0 else 1) in *.
 pose proof (lin3xu0_row.row_reg k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as RA. pose proof (proj1 RA) as Rs0. pose proof (proj1 Rs0) as Big.
 pose proof (lin3h78_wide.ap_form _ Rs0) as Ap. pose proof (lin3w11_rows.size_pow _ Big) as Sp. assert (X0:(0<X)%Z) by (apply Z.pow_pos_nonneg;lia).
 assert (On:lin3xu2_core.onStrip P n y).
 { assert (E1:(scale P=4*scale (P-1))%Z) by (rewrite <-lin3e774_residue.scaleS;f_equal;lia).
   unfold n,lin3xu2_core.onStrip,lin3e775_seed.lowStart in *. unfold chargeAt in *. cbn [lin3xu2_seed.raise]. replace (S (P-1)) with P by lia. rewrite !lin3e774_residue.scaleS. change X with (scale P) in *.
   destruct (Z.leb_spec (15*(12*Z.of_nat P+16+4*y)) (472*scale P));cbn [lin3xu2_seed.raise];rewrite ?lin3e774_residue.scaleS;replace (S (P-1)) with P by lia;lia. }
 destruct (lin3xw4_row.row_scale k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as (H2 & H3).
 assert (Pn:n<=P/2 /\ P/2<=P) by (assert (1<=P/2) by (apply Nat.div_le_lower_bound;(clear - Big;lia));assert (P/2<=P) by (apply Nat.Div0.div_le_upper_bound;(clear - Big;lia));unfold n;destruct (Z.leb _ _);(clear - H H0;lia)).
 assert (Date:forall m',S u<m' -> 0<wideMarker d r (m'-1) -> lin3xx7_link.lowDate d r u m' (S j) n).
 { intros m' Jm' Last'. pose proof (lin3xu0_row.row_ready k j (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia)) as Rd.
   unfold lin3xx7_link.lowDate. cbv zeta. change (rowPrice d r u) with y.
   split;[exact RA|]. split;[exact (lin3xu0_row.row_plain k j (PeanoNat.Nat.lt_le_incl _ _ K) J)|]. split;[rewrite (lin3xu0_row.row_kap k j (PeanoNat.Nat.lt_le_incl _ _ K) J);exact (lin3e305_room.kap_all k (S j) ltac:(lia))|].
   split;[intros _;exact Rd|]. split;[(clear - Jm';lia)|]. split;[lia|].
   unfold chargeAt in Lo.
   split;[refine (lin3xu0_row.over_quarter k j _ (PeanoNat.Nat.lt_le_incl _ _ K) J _);lia|]. split;[lia|]. split;[(clear - Ap Big Cap Sp;lia)|]. split.
   - split;[exact Ev|]. split;[exact Cap|]. split;[exact (conj On Rm)|]. split;[exact H2|]. split;[unfold n;destruct (Z.leb _ _);lia|]. split;[lia|].
     apply (lin3xw4_res.row_windowed k j y (PeanoNat.Nat.lt_le_incl _ _ K) J). destruct Rd as (_ & _ & _ & _ & _ & Mk). exact (Mk u (u/2) (le_n _) (le_n _)).
   - split;[exact Last'|]. split;[intros a A;exact (lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j (PeanoNat.Nat.lt_le_incl _ _ K) J) A)|]. exact (lin3ya2_lean.row_clear k j (S u) (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) ltac:(lia)). }
 pose proof (Date m Jm Last) as H.
 exists (slotOf (fun P=>lin3xu2_row.cascadeBack P n)).
 pose proof (lin3xx7_link.slot_deep d r u m (S j) n H) as Sd. pose proof (lin3xx7_link.low_slot d r u m (S j) n H) as Hs. pose proof (lin3xx7_link.row_mod d r u m (S j) n H) as X3.
 pose proof (lin3xx7_link.old_intact d r u m (S j) n H) as Old.
 pose proof H as (_ & Pl & _ & Rdy & _ & _ & Q & Yp & _ & (_ & _ & _ & _ & N1 & N2 & W) & _). destruct (Rdy ltac:(lia)) as (V & L & Rp & Du & Li & Mk).
 destruct Sd as (js & g & b & F & Fee & Dr & Ff).
 split.
 { apply law_from13.
 - exact (Z.le_lt_trans _ _ _ Cap (lin3xy0_row.toll_ap k j (PeanoNat.Nat.lt_le_incl _ _ K) J)).
 - intros A R z c Fl Wk St Rt.
   apply (lin3xx7_strip.deep_visit (fun P=>lin3xu2_row.cascadeBack P n) A d r (S j) u m R z c Fl Wk ltac:(clear - Jm;lia) Rdy Q ltac:(clear - Big H3;lia) Cap Ev ltac:(clear - U13;lia));[|rewrite F;exact Fee|exact St|exact Rt].
   exact (lin3xx7_strip.low_walk d r u V Rp Du Old ltac:(clear - U13;lia) ltac:(clear - Big H3;lia) Cap H2 n N1 W On).
 - intros m' Dm Dl mg fr lo hi R0 R1 Q1 Q2. exact (lin3xx7_link.low_walk_row d r u m' (S j) n (Date m' Dm Dl) mg fr lo hi R0 R1 Q1 Q2).
 - exact (lin3xx7_link.layers d r u m (S j) n H).
 - destruct (rok j) as (R0 & R1). exists (lin3xw4_read.growD P b). split;[unfold lin3xw4_read.growD;destruct b;(clear - Big;lia)|]. split;[unfold lin3xw4_read.growD;destruct b;(clear - Big;lia)|].
   intros q s Q1 Q2 Fr. unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F,<-Ff.
   exact (lin3xx7_read.read_slot P (dh d) n y (proj1 RA) (proj1 (proj2 RA)) (proj1 (proj2 Pl)) X3 H2 N1 N2 W (Z.lt_le_incl _ _ Yp) Cap Hs On _ g b q s R0 R1 Dr Q1 Q2 Fr). }
 { intros mg R0 R1. pose proof (lin3xw4_row.row_scale k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as _. unfold lin3xw4_visit.deepSlot. rewrite F,<-Ff. destruct Dr as (Gu & Rm').
   assert (Lr:forall r0,r0<4 -> lin3xx7_read.roomFor P n y g r0 -> forall q s,Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+(4*P+13)<=limit P -> lin3e714_reserve.margin mg (lin3e93_sweep.p4 P) lin3e93_sweep.KE 0 q 3 s ->
     exists o l e,lin3xu3_core.StepX 0 s o l e /\ lin3e714_reserve.margin (mg+1) (lin3e93_sweep.p4 (Pnx P)) lin3e93_sweep.K1 (1-0) (q+2*P+6+0) r0 e /\ forall R,den (lin3xu2_row.cascadeBack P n y g R) 0inf=o (den R 0inf)).
   { intros r0 R4 Rf q s Q1 Q2 M. exact (lin3xx7_read.low_read P (dh d) n y (proj1 RA) (proj1 (proj2 RA)) (proj1 (proj2 Pl)) X3 H2 N1 N2 W (Z.lt_le_incl _ _ Yp) Cap Hs On 0 mg g r0 q s ltac:(clear;lia) R4 Gu Rf R0 R1 Q1 ltac:(clear - Q2;lia) (or_introl M)). }
   destruct b as [gf|].
   + destruct Rm' as (Rm1 & Pb & Rb). exists (4*P+13). split;[(clear;lia)|]. intros q s Q1 Q2 M. destruct (Lr 1 ltac:(lia) Rm1 q s Q1 Q2 M) as (o1 & l1 & e1 & S1 & M1 & D1).
     pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;(clear - Big;lia))) as Lm.
     destruct (lin3xu3_core.lone_word (mg+1) P 1 (q+2*P+6+0) e1 gf ltac:(clear;lia) ltac:(unfold lin3f10_guard.rOK in R1;(clear - R1;lia)) ltac:(clear - Big;lia) (proj1 (proj2 Pl)) (proj1 (proj2 RA)) ltac:(unfold Pnx in Q1;(clear - Big Q1;lia)) ltac:(clear - Big Q2;lia) Pb Rb M1) as (e & It & End).
     do 2 eexists. exists e. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ S1 (lin3f79_base.vitemVC_okL _ _ _ It))|]. split.
     * replace (q+(4*P+13)) with (q+2*P+6+0+1+(2*P+3)+3) by lia. exact End.
     * intro R. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
   + exists (2*P+6). split;[lia|]. intros q s Q1 Q2 M. destruct (Lr 3 ltac:(lia) Rm' q s Q1 Q2 M) as (o1 & l1 & e1 & S1 & M1 & D1).
     exists o1,l1,e1. split;[exact S1|]. split;[replace (q+(2*P+6)) with (q+2*P+6+0) by lia;exact M1|exact D1]. }
Qed.
End Row.
End lin3xy6_law.

Module lin3ya4_lean0.
(* The child's reading of a leaning row (price between AP and the toll; lin3xv4_visit.leanRow, lin3xv4_link.leanDate), any row, either parity of its date.
   lean_guards : behind the first date every layer keeps two markers less than the one before (lin3f26_generic.row_guards): strict also at the first layer, because the price is above AP at the row's date.
   lean_slot   : the slot (the fallen word, the bare gap, the fee, the older word) at head digit 0; growth at most 4 P + 10.
   lean_read   : the whole row, from any front; exit lin3xv4_link.leanFront x (FV at dates 1, 2 mod 4, F1 at dates 3, 0); margin up by one. For the register StepM the row is lin3xv4_link.lean_walk; this is the register StepOKL. *)
Import lin3b2_rle lin3e17_val lin3e20_zone lin3e41_tow lin3e573_order lin3e659_bound lin3e105_skel lin3e714_train lin3e93_sweep lin3e714_reserve
 lin3f10_guard lin3e227_upper lin3e525_tick.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation frontAt := lin3f27_link.frontAt.
Local Notation frontL := lin3xv4_read.frontL.
Local Notation markFit := lin3xv7_read.markFit.
Local Opaque p4 lin3e111_marg.BQ valueAt wideMarker.
Section Slot.
Variables (P K:nat) (x:Z) (G:N).
Hypothesis Big : 976<=P.
Hypothesis Lo : (3*tollL P-3*x<=8*4^Z.of_nat P+100*Z.of_nat P)%Z.
Hypothesis Hi : (100*x<=1066*4^Z.of_nat P)%Z.
Hypothesis KP : 1<=K<P.
Hypothesis Dk : (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z.
Hypothesis Gg : (p4 (P-10)<=Z.of_N G-4*(tollL P-x)-12<=64*p4 (Pnx P))%Z.
Local Notation g := (Z.to_N (Z.of_N G-4*(tollL P-x)-12)).
Lemma word_zero mg b r q s : rOK (mg+1) -> lin3xv4_read.wordAt P r b -> 65<=q -> q+2*P+4<=limit P -> margin (mg+1) (p4 (Pnx P)) KV 0 q r s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\ frontAt (mg+1) (Pnx P) (frontL b) y e /\ q<=y<=q+2*P+3 /\ forall T,den (runsB P b T) 0inf=o (den T 0inf).
Proof.
 intros R1 W Lq Lim M. destruct b as [sv|];cbn [lin3xv4_read.wordAt lin3xv4_read.frontL] in *.
 - destruct W as (-> & Pb & Ch & Rb). pose proof (lin3f27_link.limit_mono P (2*P+1) ltac:(lia)) as L2.
   assert (WE:lin3e723_train.wideEnough P q) by (unfold lin3e723_train.wideEnough;lia).
   destruct (lin3ya4_miss1.older_word 0 P ltac:(lia) ltac:(lia) sv (mg+1) q s Ch Pb Rb R1 Lq WE M) as (o & l & e & S0 & M0 & D).
   exists o,l,e,(q+(2*P+3+0)). split;[exact S0|]. split;[exact M0|]. split;[lia|exact D].
 - subst r. do 2 eexists. exists s,q. split;[exact (lin3f79_base.vtrainC_okL [] s s eq_refl)|]. split;[exact M|]. split;[lia|reflexivity].
Qed.
Theorem lean_slot mg a b q s : rOK mg -> rOK (mg+1) -> lin3xv4_read.slotRead P G a b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> margin mg (p4 P) KE 0 q 3 s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\ frontAt (mg+1) (Pnx P) (frontL b) y e /\ q<=y<=q+4*P+10 /\
  forall T,den (trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)) 0inf=o (den T 0inf).
Proof.
 intros R0 R1 W Q Lim H.
 destruct (lin3exi_bottom.size_facts P Big) as (w & EW & Ew & Wp & T1 & T2 & _).
 assert (Hl:(p4 (P/2)<=p4 (P-10))%Z) by (apply lin3x11_debris.p4_mono;pose proof (Nat.div_mod_eq P 2);lia).
 assert (Hp:(p4 (P/2)<=p4 P)%Z) by apply lin3xv7_read.half_le.
 assert (Pu:(p4 P<=p4 (Pnx P))%Z) by (apply lin3x11_debris.p4_mono;unfold Pnx;lia).
 destruct (lin3xt2_read.tail_ok P K x Big Lo Hi KP Dk) as (Fl & Ll & Lr).
 pose proof (lin3f27_link.p4_nonneg (P-10)) as N0.
 assert (Fit:Forall (markFit P) (sixGap P::lin3xt2_read.tailGs P K x)).
 { constructor;[exact (lin3xx3_read.six_fit P (P/2) P (lin3xx3_fit.half_floor P ltac:(clear - Big;lia)) ltac:(pose proof (Nat.div_mod_eq P 2);(clear - Big H0 KP;lia)) (le_n _))|]. eapply Forall_impl;[|exact Fl]. intros h Hh. cbv beta in Hh. unfold lin3xv7_read.markFit. lia. }
 assert (Rf:markFit P g) by (unfold lin3xv7_read.markFit;lia).
 assert (Rr:rN g=rN G).
 { unfold rN. apply Nat2Z.inj. rewrite !N_nat_Z,!N2Z.inj_mod,Z2N.id by lia. change (Z.of_N 4) with 4%Z.
   replace (Z.of_N G-4*(tollL P-x)-12)%Z with (Z.of_N G+(-(tollL P-x)-3)*4)%Z by ring. apply Z_mod_plus_full. }
 destruct (lin3xz3_train.first_train 0 P (P/2) ltac:(clear;lia) (lin3xx3_fit.half_floor P ltac:(clear - Big;lia)) K _ _ g mg q s Fit ltac:(intro b0;cbn [lin3exi_bottom.endRes];apply Lr) ltac:(clear - Big KP;lia) ltac:(cbn [length];rewrite Ll;(clear - Big KP;lia)) Rf R0 R1 Q Lim (or_introl H)) as (o & l & e & Run & Mg & D).
 cbn [length] in Mg. rewrite Ll,Rr in Mg. replace (q+(S (P-K+1)+K+3)) with (q+P+5) in Mg by lia.
 assert (Sh:forall T,trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)=trailRuns (sixGap P::lin3xt2_read.tailGs P K x) (runsA K (Some g) (runsA P a (runsB P b T)))) by reflexivity.
 destruct a as [y|];cbn [lin3xv4_read.slotRead] in W.
 - destruct W as (Rg & Yr & Wb). rewrite Rg in Mg.
   destruct (lin3xz3_train.next_train 0 P (P/2) ltac:(clear;lia) (lin3xx3_fit.half_floor P ltac:(clear - Big;lia)) P y (mg+1) (q+P+5) e ltac:(pose proof (Nat.div_mod_eq P 2);(clear - Big H0 KP;lia)) ltac:(unfold lin3xx3_fit.fitF;(clear - Big EW Ew Hl KP Wp Yr;lia)) R1 ltac:(clear - Big KP Q;lia) ltac:(clear - Big KP Lim;lia) Mg) as (o2 & l2 & e2 & Run2 & M2 & D2).
   destruct (word_zero mg b (rN y) (q+P+5+P+2) e2 R1 Wb ltac:(clear - Big KP Q;lia) ltac:(clear - Lim;lia) M2) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3).
   do 2 eexists. exists e3,y3. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run3))|]. split;[exact M3|]. split;[lia|].
   intro T. rewrite Sh,D,D2,D3. reflexivity.
 - destruct (word_zero mg b (rN G) (q+P+5) e R1 W ltac:(lia) ltac:(lia) Mg) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3).
   do 2 eexists. exists e3,y3. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Run3)|]. split;[exact M3|]. split;[lia|].
   intro T. rewrite Sh,D. cbn [runsA]. rewrite D3. reflexivity.
Qed.
End Slot.
Section Lean.
Variables (d:ldat) (r:Z) (x m i:nat).
Hypothesis H : lin3xv4_link.leanDate d r x m i.
Local Notation P := (dP d).
Local Notation rowGrow := lin3f27_link.rowGrow.
Theorem lean_guards : lin3f26_generic.row_guards d r (S x) (x/2) (m-S x).
Proof.
 pose proof (lin3xv4_link.layers d r x m i H) as Ly. pose proof (lin3xv4_link.band d r x m i H) as (By & _). pose proof (lin3zg_row.half_le x) as Hx.
 pose proof H as (_ & _ & _ & Rd & Jm & X12 & _). destruct (Rd ltac:(lia)) as (V & L & _). destruct V as (D & _ & Cap & _).
 destruct (lin3e663_drift.reached_bar d r x (x/2) (le_n _) By) as (Fo & Wx).
 pose proof (proj2 (lin3e663_drift.next_bar d r x i D Cap L Fo)) as N1. pose proof (lin3xe5_cut.retreat_two i) as R2.
 assert (H6:6<=x/2) by (apply Nat.div_le_lower_bound;lia).
 intros a Ja. cbv zeta. destruct (Ly a Ja) as (Z0 & Kp & Fi & _). split;[exact Z0|]. split;[|split;[exact Kp|exact Fi]].
 destruct a as [|a];cbn [lin3e716_iter.savedCount].
 - rewrite Nat.add_0_r. lia.
 - destruct (Ly a ltac:(lia)) as (_ & (_ & _ & Fa & _) & _).
   pose proof (proj2 (lin3e663_drift.next_bar d r (S x+a) i D Cap L Fa)) as Dn. rewrite (Nat.add_succ_r (S x) a) in Z0 |- *. lia.
Qed.
Theorem lean_read mg fr q s : rOK mg -> rOK (mg+1) -> 64<=q -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q+(m-S x)*(P+3) -> q+rowGrow d r x m+3<=limit P -> frontAt mg P fr q s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\ frontAt (mg+1) (Pnx P) (lin3xv4_link.leanFront x) y e /\ q<=y<=q+rowGrow d r x m /\
  forall T,den (lin3xv4_visit.leanRow d r x m T) 0inf=o (den T 0inf).
Proof.
 intros R0 R1 Q64 Lo Hi St.
 pose proof H as (R & Pl & _ & Rd & Jm & X12 & _ & _ & Hb & _ & Last & _ & Cl). destruct (Rd ltac:(lia)) as (V & L & Rp & _ & Li & _).
 pose proof (proj1 (proj1 R)) as Big. pose proof (lin3zg_row.half_le x) as Hx. pose proof (lin3xv4_link.slot_ok d r x m i H) as Sl.
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He).
 pose proof lean_guards as Gd. assert (R1':(1<=mg)%Z) by (unfold rOK in R0;lia).
 unfold rowGrow in *. unfold lin3xv4_visit.leanRow,lin3e766_roll.afterPasses.
 assert (Et:exists a,m-S x=S a /\ m-x=S (S a)) by (exists (m-S x-1);lia). destruct Et as (a & Et & Et'). rewrite Et,Et' in *.
 assert (Sa:savedCount d r (S x) (x/2) (S a)=wideMarker d r (m-1)) by (cbn [lin3e716_iter.savedCount];f_equal;lia).
 assert (Sb:savedCount d r x (x/2) (S (S a))=wideMarker d r (m-1)) by (cbn [lin3e716_iter.savedCount];f_equal;lia).
 rewrite Sa. rewrite Sb in *. rewrite (Nat.mul_succ_l (S a)) in Hi|-*. set (pr:=S a*(P+3)) in *.
 pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg. replace (S (m-1)) with m in Tg by lia. destruct Tg as [Len Tg].
 set (c:=wideMarker d r (m-1)) in *.
 destruct (lin3f27_link.gaps_front mg P fr _ q s R1' ltac:(clear - Big;lia) Tg Q64 ltac:(rewrite Len;(clear - Big Hi Jm c pr;lia)) St) as (e1 & E1 & M1). rewrite Len in M1. pose proof (lin3f27_link.gapAdj_le fr c) as Adj.
 pose proof (lin3f79_base.vtrainC_okL _ _ _ E1) as Run1.
 set (f:=match fr with lin3f27_link.F1=>true | _=>false end).
 assert (M1':lin3f17_row.rowAt mg P f (q+c-lin3f27_link.gapAdj fr c) 3 e1).
 { unfold f. destruct c as [|c0];[(clear - Last;lia)|]. unfold lin3f27_link.frontAt in M1. destruct fr;exact M1. }
 destruct (lin3f80_f26_generic.row_rewind_c d r (S x) ltac:(clear - Big;lia) Li Hp Hm He mg (S x) (x/2) (S a) R1' (le_n _) Gd f (q+c-lin3f27_link.gapAdj fr c) e1 ltac:(clear - Adj Jm Last Q64 c;lia)
   ltac:(fold pr;rewrite Sa;destruct f;(clear - Big Hi Jm Last Q64 c pr;lia)) M1') as (o2 & l2 & e2 & w & Run2 & M2 & Sz & D2).
 fold pr in Sz. rewrite Sa in Sz. cbn iota in M2,Sz.
 assert (H6:6<=x/2) by (apply Nat.div_le_lower_bound;(clear - X12;lia)).
 assert (W:q+pr<=w<=q+c+pr+x/2+1) by (destruct f;(clear - Adj H6 Jm Last Q64 Sz c pr;lia)). clear Sz.
 destruct (lin3xv4_link.drop_nums d r x m i H) as (N3 & N4). cbv zeta in N3,N4.
 unfold lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r x) as [[[j G] sa] sb].
 destruct Sl as (Gg & Rs & Ff).
 destruct (lean_slot P _ (lin3e570_row.rowPrice d r x) G Big (lin3xv4_link.low_band d r x m i H) Hb N3 N4 Gg mg sa sb w e2 R0 R1 Rs ltac:(clear - Jm Lo W c pr;lia) ltac:(clear - Hi Jm W c pr;lia) M2) as (o3 & l3 & e & y & Run3 & M3 & Wy & D3).
 do 2 eexists. exists e,y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run3))|].
 split;[rewrite <-Ff;exact M3|]. split;[lia|].
 intro T. rewrite lin3e20_zone.trailRuns_den,lin3e331_unit.markers,D2,D3. reflexivity.
Qed.
End Lean.
End lin3ya4_lean0.

Module lin3ze2_read.
(* The child's register (step StepOKL) reads the lean rear of an unpaid row from KE or KV, head 0 (lin3xu3_core.frontX 0), any floor f.   From F1 (K1, head 1): lin3xz1_read1 at x0 = 0.
   Every size P. *)
Import lin3r_rules lin3b2_rle lin3b1_jump lin3e17_val lin3e20_zone lin3e51_sweepv lin3e35_hcr lin3e105_skel lin3e111_marg lin3e123_tg lin3e525_tick
 lin3e714_reserve lin3e714_step lin3e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3f23_read lin3f27_link lin3h97_link.
Local Notation endRes := lin3exi_bottom.endRes.
Local Notation fitF := lin3xx3_fit.fitF.
Local Notation StepOKL := lin3f79_base.StepOKL.
Local Notation transL := lin3f79_base.StepOKL_trans.
Local Opaque p4 BQ.
Section Train.
Variables (P f:nat).
Hypothesis Fo : lin3xx3_fit.floorOK P f.
(* The lean rear from KE or KV, head 0, any floor, with the marks as premises. *)
Theorem lean_zeroX K x G mg a b q s : let g:=Z.to_N (Z.of_N G-4*(lin3e227_upper.tollL P-x)-12) in 976<=P -> 1<=K<P -> Forall (fitF P f) (sixGap P::lin3xt2_read.tailGs P K x) -> length (lin3xt2_read.tailGs P K x)=P-K+1 -> (forall b0,endRes b0 (lin3xt2_read.tailGs P K x)=2) ->
 fitF P f g -> rN g=rN G -> rOK mg -> rOK (mg+1) -> lin3xv4_read.slotRead P G a b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> lin3xu3_core.frontX 0 mg P q s ->
 exists o l e y,StepOKL s o l e /\ lin3f27_link.frontAt (mg+1) (Pnx P) (lin3xv4_read.frontL b) y e /\ q<=y<=q+4*P+13 /\
  forall T,den (trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)) 0inf=o (den T 0inf).
Proof.
 intros g Big KP Fl Ll Lr Rf Rr R0 R1 W Q Lim H. pose proof Fo as (_ & Fl1 & Fl2 & _). assert (F2:2*f<=P) by (pose proof (Nat.div_mod_eq P 2);(clear - Fl2 H0 KP;lia)). clear Fl2.
 assert (Hh:(p4 f<=p4 P)%Z) by (apply lin3x11_debris.p4_mono;lia).
 destruct (lin3xz3_train.first_train 0 P f ltac:(clear;lia) Fo K _ _ g mg q s Fl ltac:(intro b0;cbn [lin3exi_bottom.endRes];apply Lr) ltac:(clear - Big KP;lia) ltac:(cbn [length];rewrite Ll;(clear - Big KP;lia)) Rf R0 R1 Q ltac:(clear - Lim;lia) H) as (o & l & e & Run & Mg & D).
 cbn [length] in Mg. rewrite Ll,Rr in Mg. replace (q+(S (P-K+1)+K+3)) with (q+P+5) in Mg by lia.
 assert (Sh:forall T,trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)=trailRuns (sixGap P::lin3xt2_read.tailGs P K x) (runsA K (Some g) (runsA P a (runsB P b T)))) by reflexivity.
 destruct a as [y|];cbn [lin3xv4_read.slotRead] in W.
 - destruct W as (Rg & Yr & Wb). rewrite Rg in Mg.
   destruct (lin3xz3_train.next_train 0 P f ltac:(clear;lia) Fo P y (mg+1) (q+P+5) e ltac:(clear - Big F2 KP;lia) ltac:(unfold lin3xx3_fit.fitF;(clear - Hh KP Yr;lia)) R1 ltac:(clear - Big KP Q;lia) ltac:(clear - Big KP Lim;lia) Mg) as (o2 & l2 & e2 & Run2 & M2 & D2).
   destruct (lin3ya4_lean0.word_zero P K G Big KP mg b (rN y) (q+P+5+P+2) e2 R1 Wb ltac:(lia) ltac:(lia) M2) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3).
   do 2 eexists. exists e3,y3. split;[exact (transL _ _ _ _ _ _ _ Run (transL _ _ _ _ _ _ _ Run2 Run3))|]. split;[exact M3|]. split;[lia|].
   intro T. rewrite Sh,D,D2,D3. reflexivity.
 - destruct (lin3ya4_lean0.word_zero P K G Big KP mg b (rN G) (q+P+5) e R1 W ltac:(lia) ltac:(lia) Mg) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3).
   do 2 eexists. exists e3,y3. split;[exact (transL _ _ _ _ _ _ _ Run Run3)|]. split;[exact M3|]. split;[lia|].
   intro T. rewrite Sh,D. cbn [runsA]. rewrite D3. reflexivity.
Qed.
End Train.
End lin3ze2_read.
