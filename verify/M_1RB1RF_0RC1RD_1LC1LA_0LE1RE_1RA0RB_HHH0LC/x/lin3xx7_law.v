(* lin3xx7_law, by hand (stage lin3xx7): ROW LAWS AS A STATE.  A row at an unpaid date whose visit and reading are proved can stand in a list of rows, whatever its tape.
   LawF k j S f : row j of level k is unpaid at its date, and S (a map of runs) is what the visit leaves of the slot: the visit in any clock up to the deadline, and the walkB of the next register with front f out;
                  the walk also with the deadline raised by one, marker 0 saved or gone there (lin3xu0_state.raisedOK).
   gone_gen     : the walk one date past the deadline with marker 0 gone, for any slot that a register reads (lin3xy0_link.lean_gone with the slot a hypothesis);
   law_low      : even date, price at most AP, 15 A > 352 X (this stage, lin3xx7_link);  law_deep : lin3xw4 (strips past AP);  law_train : lin3xw4b (whole train);  law_lean : an odd date from AP on (lin3xv4).
   No level cap, no width, no test. *)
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
(* a slot that a register reads *)
Definition slotRead P mg f (S0:list run->list run) : Prop := exists gr,gr<=4*P+13 /\ 1<=gr /\ forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> frontX 1 mg P y s ->
 exists o l e,StepM s o l e /\ stateG (mg+1) (Pnx P) (f,3) (y+gr) e /\ forall R,den (S0 R) 0inf=o (den R 0inf).
Section Gone.
Variables (d:ldat) (r:Z) (x m:nat).
Local Notation P := (dP d).
Hypothesis Big : 976<=P.
Hypothesis Pl : lin3e725_tag.plainRow d r.
Hypothesis Rp : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis X12 : 12<=x.
Hypothesis Jm : S x<m.
Hypothesis Cl : lin3f56_lean.clearOK d r (S x).
Hypothesis Gd0 : lin3v13_scan.guardsV d r (S x) (x/2) (m-S x).
Hypothesis Sp : lin3exv_edge.spentMark d r m.
Hypothesis Two : 1<wideMarker d r (m-1).
Hypothesis Dg : lin3e716_turn.digitOK d r m.
Hypothesis T0 : (0<=tollL P)%Z.
Theorem gone_gen S0 f mg fr lo hi : slotRead P mg f S0 -> rOK mg -> rOK (mg+1) -> fr<>FV -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x (S m)+4<=limit P ->
 walkB mg P (fr,3) (f,3) lo hi (rowGrow d r x (S m)) 1 (fun T=>afterPasses d r (S x) (x/2) (S m) (S0 T)).
Proof.
 intros (gr & G1 & G0 & Rd) R0 R1 Nf Lo Hi q s Q St.
 pose proof Gd0 as Gd. assert (Hx:x/2<=x) by (apply Nat.Div0.div_le_upper_bound;lia).
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He).
 assert (Ok:lin3h97_row.rowOK d r (S x)) by (split;[lia|exact (conj Li (conj Hp (conj Hm He)))]).
 pose proof (lin3x92_cap.marker_gone d r m (proj1 Sp)) as W0.
 assert (Et:exists a,m-S x=S a) by (exists (m-S x-1);lia). destruct Et as (a & Et). rewrite Et in Gd.
 assert (Sa:savedCount d r (S x) (x/2) (S a)=wideMarker d r (m-1)) by (cbn [lin3e716_iter.savedCount];f_equal;lia).
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gd) as Sv.
 pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg. replace (S (m-1)) with m in Tg by lia. rewrite <-Sa in Tg.
 unfold lin3f27_link.rowGrow,lin3e766_roll.afterPasses in *. replace (S m-S x) with (S (S a)) by lia. replace (S m-x) with (S (S (S a))) in * by lia.
 rewrite (lin3xy0_link.saved_gone d r (S x) (x/2) m a ltac:(lia) W0). rewrite (lin3xy0_link.saved_gone d r x (x/2) m (S a) ltac:(lia) W0) in *. rewrite (Nat.mul_succ_l (S (S a))) in Hi|-*.
 destruct (lin3xy0_read.gone_scan d r (S x) (x/2) m a mg fr q s R0 Big Pl Ok Cl Dg ltac:(lia) Gd Tg ltac:(rewrite Sa;exact Two) T0 Sp Nf ltac:(unfold Pnx in Lo;lia) ltac:(lia) St) as (o1 & l1 & e1 & y & Run1 & Ar & Ey & D1).
 destruct (Rd y e1 ltac:(lia) ltac:(lia) Ar) as (o2 & l2 & e & Run3 & M3 & D2).
 do 3 eexists. exists (y+gr).
 split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run1 Run3)|]. split;[exact M3|]. split;[lia|]. split;[lia|].
 intro T. change (lin3e594_prefix.passGaps d r (S m) 0) with (@nil N). etransitivity;[exact (D1 _)|]. rewrite D2. reflexivity.
Qed.
End Gone.
(* THE STATE *)
Definition lawRow k j (m:nat) (S0:list run->list run) (T:list run) : list run := afterPasses (rD k j) (rR k j) (S (rU k j)) (rU k j/2) m (S0 T).
Definition LawF k j (S0:list run->list run) (f:lin3f27_link.front) : Prop := let d:=rD k j in let r:=rR k j in let u:=rU k j in let P:=dP d in
 S u<rM k j /\ 13<=u /\ (rowPrice d r u<tollL P)%Z /\
 (forall A R z c,lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (rowIn d r) (rM k j) A -> A R u z c -> lin3e729_caller.returnedRow d r u z [] ->
   exists dst,c -[tm]->* dst /\ A (lawRow k j (rM k j) S0 R) (rM k j) [] dst) /\
 (forall b fr lo hi,(b=true -> raisedOK k j /\ fr<>FV) -> Z.to_nat (10+Z.of_nat j-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r u (lim k j b)+4<=limit P ->
   walkB (10+Z.of_nat j)%Z P (fr,3) (f,3) lo hi (rowGrow d r u (lim k j b)) 1 (lawRow k j (lim k j b) S0)).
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
(* what every law needs of the row *)
Hypothesis RwD : lin3xw4_row.rowDate k j m.
Hypothesis Ev : u mod 2=0.
Lemma digit_last : S u<m -> 13<=u -> lin3e716_turn.digitOK d r m.
Proof.
 intros Jm U13. destruct (lin3xu0_row.row_ready k j K J ltac:(lia)) as (V & Li & _ & _ & _ & Mk).
 destruct (next_paid k j d r u K (lin3xu0_row.row_is k j K J) ltac:(lia) (past_ceiling k j K J ltac:(lia))) as (Pd & _).
 destruct (lin3e663_drift.reached_bar d r (S u) (S u/2) (le_n _) (Z.lt_le_trans _ _ _ (lin3xy0_row.toll_ap k j K J) Pd)) as (Fo & _).
 assert (Mk1:lin3e695_turn.markedFrom d r (S u)) by (intros a b A B;refine (Mk a b ltac:(lia) _);pose proof (Nat.div_mod_eq u 2);pose proof (Nat.div_mod_eq (S u) 2);lia).
 exact (lin3e716_turn.digits_from d r (S j) (S u) V Li Mk1 Fo m ltac:(lia)).
Qed.
Lemma date13 : 13<=u. Proof. pose proof RwD as (_ & B & _). lia. Qed.
Lemma date_up b : (b=true -> (valueAt d r m 0<=AP P)%Z) -> lin3xw4_row.rowDate k j (lim k j b).
Proof.
 intro Sv. pose proof RwD as (A & B & _ & D). split;[exact A|]. split;[exact B|]. split;[unfold lim;destruct b;lia|]. exact (lim_pos k j b K J ltac:(lia) D Sv).
Qed.
(* from a law given at every last date, and the slot's reading, the state *)
Theorem law_from (S0:list run->list run) f : (y<tollL P)%Z ->
 (forall A R z c,lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (rowIn d r) m A -> A R u z c -> lin3e729_caller.returnedRow d r u z [] -> exists dst,c -[tm]->* dst /\ A (lawRow k j m S0 R) m [] dst) ->
 (forall m',lin3xw4_row.rowDate k j m' -> forall mg fr lo hi,rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r u m'+4<=limit P -> walkB mg P (fr,3) (f,3) lo hi (rowGrow d r u m') 1 (lawRow k j m' S0)) ->
 lin3v13_scan.guardsV d r (S u) (u/2) (m-S u) -> slotRead P (10+Z.of_nat j) f S0 -> LawF k j S0 f.
Proof.
 intros Tl Vs Wk Gd Rd. pose proof RwD as (Jm & Bg & _). pose proof date13 as U13. destruct (rok j) as (R0 & R1).
 split;[exact Jm|]. split;[exact U13|]. split;[exact Tl|]. split;[exact Vs|]. intros b fr lo hi Rs Lo Hi.
 destruct b;[|exact (Wk _ (date_up false ltac:(discriminate)) _ fr lo hi R0 R1 Lo Hi)].
 destruct (Rs eq_refl) as ([Sv|Sp] & Nf);[exact (Wk _ (date_up true (fun _=>Sv)) _ fr lo hi R0 R1 Lo Hi)|].
 destruct (lin3xu0_row.row_ready k j K J ltac:(lia)) as (_ & _ & Rp & _ & Li & _).
 exact (gone_gen d r u m (proj1 (proj1 (lin3xu0_row.row_reg k j K J))) (lin3xu0_row.row_plain k j K J) Rp Li ltac:(lia) Jm (lin3xu0_row.row_clear k j (S u) K J ltac:(lia)) Gd Sp
  (lin3xy0_row.two_before k j K J ltac:(lia) Sp) (digit_last Jm U13) (lin3xy0_row.toll_pos k j K J) S0 f _ fr lo hi Rd R0 R1 Nf Lo Hi).
Qed.
Local Notation slotOf back := (lin3xw4_visit.deepSlot back d (rowPrice d r u) (lin3e729_caller.returnFields d r u)).
(* ---- price at most AP *)
Definition lowRoom : Prop := u mod 4=2 \/ (150*chargeAt P (lin3xu2_core.lowered P (if Z.leb (15*chargeAt P y) (472*X) then 0 else 1) y)<=3999*X)%Z.
Theorem law_low : (y<=AP P)%Z -> (352*X<15*chargeAt P y)%Z -> lowRoom -> exists S0 f,LawF k j S0 f.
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
 assert (Date:forall m',lin3xw4_row.rowDate k j m' -> lin3xx7_link.lowDate d r u m' (S j) n).
 { intros m' (Jm & Bg & Lm & Last). pose proof (lin3xu0_row.row_ready k j K J ltac:(lia)) as Rd.
   unfold lin3xx7_link.lowDate. cbv zeta. change (rowPrice d r u) with y.
   split;[exact RA|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[rewrite (lin3xu0_row.row_kap k j K J);exact (lin3e305_room.kap_all k (S j) ltac:(lia))|].
   split;[intros _;exact Rd|]. split;[lia|]. split;[lia|].
   unfold chargeAt in Lo.
   split;[refine (lin3xu0_row.over_quarter k j _ K J _);lia|]. split;[lia|]. split;[lia|]. split.
   - split;[exact Ev|]. split;[exact Cap|]. split;[exact (conj On Rm)|]. split;[exact H2|]. split;[unfold n;destruct (Z.leb _ _);lia|]. split;[lia|].
     apply (lin3xw4_res.row_windowed k j y K J). destruct Rd as (_ & _ & _ & _ & _ & Mk). exact (Mk u (u/2) (le_n _) (le_n _)).
   - split;[exact Last|]. split;[intros a A;exact (lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j K J) A)|]. exact (lin3xu0_row.row_clear k j (S u) K J ltac:(lia)). }
 pose proof (Date _ RwD) as H. pose proof RwD as (Jm & Bg & _).
 exists (slotOf (fun P=>lin3xu2_row.cascadeBack P n)),(lin3xw4_link.deepFront u).
 pose proof (lin3xx7_link.slot_deep d r u m (S j) n H) as Sd. pose proof (lin3xx7_link.low_slot d r u m (S j) n H) as Hs. pose proof (lin3xx7_link.row_mod d r u m (S j) n H) as X3.
 pose proof (lin3xx7_link.old_intact d r u m (S j) n H) as Old.
 pose proof H as (_ & Pl & _ & Rdy & _ & _ & Q & Yp & _ & (_ & _ & _ & _ & N1 & N2 & W) & _). destruct (Rdy ltac:(lia)) as (V & L & Rp & Du & Li & Mk).
 destruct Sd as (js & g & b & F & Fee & Dr & Ff).
 apply law_from.
 - exact (Z.le_lt_trans _ _ _ Cap (lin3xy0_row.toll_ap k j K J)).
 - intros A R z c Fl Wk St Rt.
   apply (lin3xx7_strip.deep_visit (fun P=>lin3xu2_row.cascadeBack P n) A d r (S j) u m R z c Fl Wk ltac:(lia) Rdy Q ltac:(lia) Cap Ev ltac:(lia));[|rewrite F;exact Fee|exact St|exact Rt].
   exact (lin3xx7_strip.low_walk d r u V Rp Du Old ltac:(lia) ltac:(lia) Cap H2 n N1 W On).
 - intros m' Dm mg fr lo hi R0 R1 Q1 Q2. exact (lin3xx7_link.low_walk_row d r u m' (S j) n (Date m' Dm) mg fr lo hi R0 R1 Q1 Q2).
 - exact (lin3xx7_link.layers d r u m (S j) n H).
 - destruct (rok j) as (R0 & R1). exists (lin3xw4_read.growD P b). split;[unfold lin3xw4_read.growD;destruct b;lia|]. split;[unfold lin3xw4_read.growD;destruct b;lia|].
   intros q s Q1 Q2 Fr. unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F,<-Ff.
   exact (lin3xx7_read.read_slot P (dh d) n y (proj1 RA) (proj1 (proj2 RA)) (proj1 (proj2 Pl)) X3 H2 N1 N2 W (Z.lt_le_incl _ _ Yp) Cap Hs On _ g b q s R0 R1 Dr Q1 Q2 Fr).
Qed.
(* ---- the strips past AP *)
Theorem law_deep : (8*X+11*Z.of_nat P+95<=y)%Z -> lin3xw4_row.underLimit P y -> exists S0 f,LawF k j S0 f.
Proof.
 intros Lo Hi. destruct (lin3xw4_row.deep_row k j K J m RwD Ev Lo Hi) as (n & H & Vs & _).
 pose proof (lin3xw4_link.slot_deep d r u m (S j) n H) as Sd. pose proof (lin3xw4_link.high_slot d r u m (S j) n H) as Hs. pose proof (lin3xw4_link.row_mod d r u m (S j) n H) as X3.
 pose proof H as (RA & Pl & _ & _ & _ & _ & Q & _ & _ & (_ & Ld & On & H2 & N1 & N2 & W) & _). destruct Sd as (js & g & b & F & Fee & Dr & Ff).
 pose proof (proj1 (proj1 RA)) as Big.
 exists (slotOf (fun P=>lin3xu2_row.highBack P n)),(lin3xw4_link.deepFront u). apply law_from.
 - exact (proj2 (lin3xw4_link.band d r u m (S j) n H)).
 - exact Vs.
 - intros m' (D1 & D2 & D3 & D4) mg fr lo hi R0 R1 Q1 Q2. refine (lin3xw4_link.deep_walk d r u m' (S j) n _ mg fr lo hi R0 R1 Q1 Q2).
   assert (Lt':S u<m') by (clear -D1 D3;lia). pose proof (lin3xu0_row.row_ready k j K J ltac:(clear -D1;lia)) as Rd.
   destruct H as (h1 & h2 & h3 & _ & _ & h6 & h7 & h8 & h9 & h10 & _ & h12 & h13).
   exact (conj h1 (conj h2 (conj h3 (conj (fun _=>Rd) (conj Lt' (conj h6 (conj h7 (conj h8 (conj h9 (conj h10 (conj D4 (conj h12 h13)))))))))))).
 - exact (lin3xw4_link.layers d r u m (S j) n H).
 - destruct (rok j) as (R0 & R1). exists (lin3xw4_read.growD P b). split;[unfold lin3xw4_read.growD;destruct b;lia|]. split;[unfold lin3xw4_read.growD;destruct b;lia|].
   intros q s Q1 Q2 Fr. unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F,<-Ff.
   exact (lin3xw4_read.read_slot P (dh d) n y (proj1 RA) (proj1 (proj2 RA)) (proj1 (proj2 Pl)) X3 H2 N1 N2 W Hs On _ g b q s R0 R1 Dr Q1 Q2 Fr).
Qed.
(* ---- the whole train *)
Theorem law_train : lin3xw4b_row.trainPrice k j -> exists S0 f,LawF k j S0 f.
Proof.
 intro Tp. destruct (lin3xw4b_row.train_row k j K J m RwD Ev Tp) as (H & Vs & _).
 pose proof (lin3xw4b_link.slot_train d r u m (S j) H) as Sd. pose proof (lin3xw4b_link.high_slot d r u m (S j) H) as Hs. pose proof (lin3xw4b_link.row_mod d r u m (S j) H) as X3.
 pose proof H as (RA & Pl & _ & _ & _ & _ & Q & _ & _ & (_ & Ld & Hi5 & H2 & J2 & X9 & Dp & W) & _). destruct Sd as (js & g & b & F & Fee & Dr & Ff).
 pose proof (proj1 (proj1 RA)) as Big.
 exists (slotOf (fun P=>lin3xu2_row.leanBack P (P/2-1))),(lin3xw4b_link.trainFront u). apply law_from.
 - exact (proj2 (lin3xw4b_link.band d r u m (S j) H)).
 - exact Vs.
 - intros m' Dm mg fr lo hi R0 R1 Q1 Q2. exact (proj2 (proj2 (lin3xw4b_row.train_row k j K J m' Dm Ev Tp)) mg fr lo hi R0 R1 Q1 Q2).
 - exact (lin3xw4b_link.layers d r u m (S j) H).
 - destruct (rok j) as (R0 & R1). exists (lin3xw4b_read.growT P b). split;[unfold lin3xw4b_read.growT;destruct b;lia|]. split;[unfold lin3xw4b_read.growT;destruct b;lia|].
   intros q s Q1 Q2 Fr. unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F,<-Ff.
   assert (Y0:(0<=y)%Z) by (pose proof (lin3xw4b_link.band d r u m (S j) H) as (B1 & _);pose proof (lin3h78_wide.ap_form _ (proj1 RA));pose proof (lin3w11_rows.size_pow _ Big);change (rowPrice d r u) with y in B1;lia).
   exact (lin3xw4b_read.train_slot P (dh d) y (proj1 RA) (proj1 (proj2 RA)) (proj1 (proj2 Pl)) H2 J2 W Hs Hi5 (conj Y0 X9) Dp _ g b q s R0 R1 Dr Q1 Q2 Fr).
Qed.
End Row.
(* ---- an ODD date from AP on (lin3xv4's lean asked 8 tops in its state; its law asks AP only) *)
Theorem law_lean k j : 7<=k -> j+4<=k -> lin3xw4_row.rowDate k j (rM k j) -> rU k j mod 2=1 -> (AP (dP (rD k j))<price k j)%Z -> (100*price k j<=1066*4^Z.of_nat (dP (rD k j)))%Z ->
 exists S0 f,LawF k j S0 f /\ f=lin3xv4_link.leanFront (rU k j).
Proof.
 intros K J RwD Od Lo Hi. set (d:=rD k j) in *. set (r:=rR k j) in *. set (u:=rU k j) in *. set (m:=rM k j) in *. set (P:=dP d) in *.
 pose proof RwD as (Jm & Bg & _ & Last). change (S u<m) in Jm. change (2*(16*k+80)<=u) in Bg.
 pose proof (lin3xu0_row.row_reg k j K J) as RA. pose proof (proj1 RA) as Rs0. pose proof (lin3h78_wide.ap_form _ Rs0) as Ap. pose proof (lin3w11_rows.size_pow _ (proj1 Rs0)) as Sp.
 assert (Date:forall m',m<=m' -> 0<wideMarker d r (m'-1) -> lin3xv4_link.leanDate d r u m' (S j)).
 { intros m' Lm L1. unfold lin3xv4_link.leanDate. cbv zeta. change (rowPrice d r u) with (price k j).
   split;[exact RA|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[unfold d;rewrite (lin3xu0_row.row_kap k j K J);exact (lin3e305_room.kap_all k (S j) ltac:(lia))|].
   split;[intros _;exact (lin3xu0_row.row_ready k j K J ltac:(change (u<m);lia))|]. split;[lia|]. split;[lia|].
   split;[refine (lin3xu0_row.over_quarter k j _ K J _);unfold P,d in *;lia|]. split;[exact Lo|]. split;[exact Hi|]. split;[intro E;exfalso;clear -Od E;lia|]. split;[exact L1|].
   split;[intros a A;exact (lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j K J) A)|]. exact (lin3xu0_row.row_clear k j (S u) K J ltac:(lia)). }
 pose proof (Date m (le_n _) Last) as H. pose proof (lin3xv4_link.band _ _ _ _ _ H) as Bd. destruct (rok j) as (R0 & R1).
 exists (lin3xv4_visit.leanSlot d (rowPrice d r u) (lin3e729_caller.returnFields d r u)),(lin3xv4_link.leanFront u). split;[|reflexivity].
 split;[exact Jm|]. split;[change (13<=u);lia|]. split;[exact (proj2 Bd)|]. split.
 - intros A R z c Fl Wk St Rt. pose proof H as (_ & _ & _ & Rdy & _ & _ & Q & _).
   exact (lin3xv4_visit.lean_visit A d r (S j) u m R z c Fl Wk ltac:(lia) Rdy Q Bd (lin3xv4_link.even_over _ _ _ _ _ H) ltac:(lia) St Rt).
 - intros b fr lo hi Rs Q1 Q2. fold d r u in Q1,Q2|-*.
   assert (Sv:forall m',m<=m' -> 0<wideMarker d r (m'-1) -> hi+rowGrow d r u m'+4<=limit P -> walkB (10+Z.of_nat j)%Z P (fr,3) (lin3xv4_link.leanFront u,3) lo hi (rowGrow d r u m') 1 (lin3xv4_visit.leanRow d r u m')).
   { intros m' Lm L1 Q3. exact (lin3ya8_z_xv4_link.lean_walk d r u m' (S j) (Date m' Lm L1) _ fr lo hi R0 R1 Q1 Q3). }
   destruct b;[|exact (Sv m (le_n _) Last Q2)]. destruct (Rs eq_refl) as ([Zr|Gn] & Nf).
   + apply (Sv (S m) ltac:(lia));[|exact Q2]. replace (S m-1) with m by lia. exact (saved_pos k j m K J ltac:(lia) Zr).
   + exact (lin3xy0_link.lean_gone d r u m (S j) H Gn (lin3xy0_row.two_before k j K J ltac:(fold m;lia) Gn) (lin3xy0_row.digits_at k j K J ltac:(fold u m;lia) Lo) _ fr lo hi R0 R1 Nf Q1 Q2).
Qed.
