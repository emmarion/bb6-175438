(* lin3yb7_w_xz0_carry (stage lin3xz0): THE CARRYING ROW ON THE LINE UP TO 5.5 X, at every table index, as a row law of lin3yb7_w_yb1_kindA with the carry flag true.
   carry_law  : row_carry (date 0 mod 4, unpaid), price at most 5.5 X, not row_edge -> rowLaw n m b true i.
   carry_lawC : the same with the flag lin3yb7_w_xy2_kind.carryL, which is true there.   So carry_mid is not a gap, and carry_top begins at 5.5 X at every index.
   Two tests of lin3yb7_w_xy1_cone.carry_kind were known at the top two rows only: the good start 8 X - A (now lin3yb7_w_xz0_mid.middle_good) and the word above ready from 5 X on (now edge_ready: the row's own window with lin3xx7_slot.all_edge).
   carry_owes : what a carrying row at any price up to AP owes to the row above (lin3yb7_w_yb1_kindA.carryOK), when that row is not tied (carry_tied stays a gap).
   No level by itself, no step bound, not a statement that the machine never halts. *)
From L3 Require lin3yb7_ready.
From L3 Require lin3yb1_carry lin3yb7_w_yb1_bare lin3yb1_crows lin3x71_child lin3x34_cap lin3x34_four lin3x17_hit lin3e534_size lin3e582_route lin3e575_gate lin3e769_ready lin3e229_hit lin3h32_line lin3h30_ladder lin3xt3_lcut lin3xt3_lrows lin3xt3_lorbit lin3ya8_z_xt3_lfree lin3ya8_z_xt0_line lin3exv_edge.
From L3 Require lin3yb1_kind lin3yb1_four lin3yb1_again lin3yb1_rows2 lin3yb1_own lin3yb1_root.
From L3 Require lin3e227_relay lin3e27_geo lin3e38_lvl lin3e40_w4 lin3e227_upper lin3e9_unit lin3e318_three lin3e39_inst lin3e41_fin lin3e41_tow lin3e565_seed lin3e565_tail lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e579_speed lin3e695_drop lin3e774_land lin3e774_residue lin3e774_third lin3e786_good lin3e772_index lin3ex6_open lin3ex6u_c_i40_toll lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3h05_origin lin3h17_e546_gate lin3h22_values lin3h32_rows lin3h36_four lin3h68_price lin3i27_grow lin3i31_tower lin3i37_inst lin3i37_row lin3i38_kept lin3i43_cut lin3i43_rows lin3w11_mass lin3w11_rows lin3x12_guard lin3x12_line lin3x17_row lin3x20_guard lin3xg2_orbit lin3xg2_row lin3xg2_rows lin3xk4_rows lin3xs6_z_xk4_kind lin3xs6_z_xg2_kind lin3xs6_z_f10_guard lin3xt3_lcut lin3xt3_lorbit lin3xt3_lrows lin3ya8_z_xt0_lkind lin3ya8_z_xt0_line lin3ya8_z_xt3_lfree lin3ya3_rows lin3xg2_free lin3xv6_kind lin3e304_many lin3e555_order lin3ya7_rest lin3e257_budget lin3h36_four
  lin3yb1_date lin3yb1_rect lin3yb1_zero lin3yb1_paid.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3e35_kap.
From L3 Require lin3yb7_w_xy1_row lin3yb7_w_xy1_one lin3yb7_w_xy1_orbit.
From L3 Require lin3xx7_slot lin3e581_paid lin3e229_hit lin3yb7_w_yb1_ckind lin3yb1_kind lin3yb7_w_xy1_kind lin3xg2_rows lin3yb7_w_xy1_cone lin3yb7_w_xy2_lean lin3yb7_w_xy2_kind lin3xu2_seed lin3e774_clock lin3e775_seed lin3yb7_w_yb1_kindA lin3yb7_w_xz0_mid lin3yb1_carry lin3e582_route lin3h32_line lin3xu0_row lin3w11_mass lin3yb1_paid.
From L3 Require Import lin3xy2_tape lin3yb7_w_xy2_rows lin3yb7_w_xz0_mid.
Unset Nia Cache.
Unset Lia Cache.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation threshold := lin3e304_many.threshold.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lP := lin3yb1_date.lP.
Local Notation lG := lin3yb1_date.lG.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation sl := lin3yb1_date.sl.
Local Notation rowGap := lin3yb1_kind.rowGap.
Local Notation spentMark := lin3exv_edge.spentMark.
Local Notation linkC := lin3yb1_crows.linkC.
Local Notation keepRow := lin3yb1_again.keepRow.
Local Notation rowEnd := lin3ya3_rows.rowEnd.
Local Notation FE := lin3f27_link.FE.
Local Notation rowGrow := lin3f27_link.rowGrow.
(* the word above is ready up to 23/8, from the row's own rectangle *)
Theorem edge_ready d W xs U H0 h b c x : lin3x17_row.rowRect d W xs U H0 -> lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (10+4*h) (5+2*h)) b -> lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (S (10+4*h)) (5+2*h)) c ->
 (0<=lin3e229_hit.hitY (dP d) b c x)%Z -> (8*lin3e229_hit.hitY (dP d) b c x+8<=23*4^Z.of_nat (2*S (dP d)+2))%Z -> lin3e582_route.childReady (2*S (dP d)+2) (lin3e229_hit.hitY (dP d) b c x).
Proof.
 intros R Mb Mc Y0 Y1. destruct (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 R)))))) (10+4*h) (5+2*h) b c x ltac:(lia) Mb Mc Y0) as (a & j & t & Wn).
 apply (lin3xx7_slot.all_edge _ a j t _ Y0);[|exact Wn]. pose proof (Z.pow_le_mono_r 4 2 (Z.of_nat (2*S (dP d)+2)) ltac:(lia) ltac:(lia)) as X2. change (4^2)%Z with 16%Z in X2. lia.
Qed.
Theorem carry_law n m b i : lin3yb1_kind.row_carry (level n) m i -> (2*lP (level n) i (lU (level n) m i)<=11*4^Z.of_nat (lSz (level n) i))%Z -> ~lin3yb1_kind.row_edge (level n) m i ->
 lin3yb7_w_yb1_kindA.rowLaw n m b true i.
Proof.
 intros (Lt & Cap & Sl) C11 Ne d W xs pm F. set (ka:=level n) in *. set (u:=lU ka m i) in *. set (D:=lM ka m i) in *.
 unfold lin3yb7_w_yb1_kindA.rowFacts in F. cbv zeta in F. fold ka in F. fold u in F. fold D in F.
 destruct F as ((K & I) & (El & Ek & Ep) & R & (Ra & Li & Co) & (Dh & Mny) & (Bw & Ma) & (U9 & Big) & Zero & (Up & Pm) & _ & _ & Dk).
 assert (Fh:dh d=dh (lin3xu0_row.rD ka i)) by tauto. assert (Fc:dc d=dc (lin3xu0_row.rD ka i)) by tauto. clear Dk.
 destruct (lin3yb1_date.split_date u U9) as (Eu & Q). assert (Eu':thirdDate (thirdLength u)+sl u=u) by (symmetry;exact Eu). pose proof (eq_ind_r (fun v=>lin3yb7_ready.dateOK (level n) (S i) v) Big Eu') as BigT.
 assert (Eg:u+2<D) by (destruct (le_lt_dec D (u+2)) as [E|E];[exfalso;apply Ne;exact (conj Lt (conj Cap E))|exact E]).
 assert (Mp0:(0<W)%Z) by (pose proof (lin3w11_mass.massR_pos ka i ltac:(clear - K;lia));lia).
 assert (Pr:rowPrice d (xs 0) u=lP ka i u).
 { change (valueAt d (xs 0) u (u/2)=lP ka i u). exact (lin3yb1_rect.value_is ka i d (xs 0) u (u/2) W (proj1 R) El Ek Bw Ma ltac:(apply Nat.Div0.div_le_upper_bound;lia)). }
 assert (Sz:dP d=lSz ka i) by exact Ep.
 assert (V8:(4^Z.of_nat (dP d)<=8*rowPrice d (xs 0%nat) u)%Z).
 { rewrite Pr,Sz. destruct (proj1 (proj2 (lin3yb1_date.date_line ka m i))) as [E|E];[fold u in E;lia|]. exact (lin3yb1_kind.eighth _ (lin3yb1_date.lCeil ka i) _ (lin3w11_rows.size_ge ka i ltac:(clear - K;lia)) eq_refl E). }
 pose proof (lin3yb7_w_xy2_lean.wind n i d W xs (thirdLength u) (sl u) K I El Ep R Co Dh BigT Fh Fc) as Wd. rewrite Eu' in Wd.
 destruct (lin3yb7_w_xy2_lean.sizes d W xs (thirdLength u) (sl u) R) as (Fa & Sp & _). pose proof (lin3h78_wide.toll_form _ (proj1 (lin3yb7_w_xy2_lean.RA d W xs (thirdLength u) (sl u) R))) as Ft.
 rewrite <-Pr,<-Sz in Cap,C11.
 pose proof (lin3yb7_w_xy1_cone.carry_kind n i d W xs (thirdLength u) (sl u) D pm K ltac:(clear - I;lia) El Ek Ep R Ra Li Co Dh Mny Bw Mp0 Q BigT Zero) as G. rewrite Eu' in G.
 destruct (G Up Pm V8 Eg ltac:(clear - Cap Fa Ft Sp;lia) Sl Cap C11 (middle_good _ _ _ Wd) (or_intror (fun b0 c0=>edge_ready d W xs _ _ (thirdLength u) b0 c0 _ R))) as (A & B & C & E).
 exists (S u),(lin3yb1_carry.bareOf d (xs 0) u (thirdLength u)),(@None (list lin3b2_rle.run->list lin3b2_rle.run)),(fun _:lin3f27_link.front=>FE).
 split;[exact (conj A eq_refl)|]. split;[exact B|]. split;[intro Rm;exact (link_plain _ _ _ _ _ _ _ _ C Rm)|]. split;[intros _ Mk Rm;exact (link_plain _ _ _ _ _ _ _ _ (E Mk) Rm)|]. split;[lia|intros _ fr;discriminate].
Qed.
Lemma carry_on k m i : 7<=k -> lin3yb1_kind.row_carry k m i -> lin3yb7_w_xy2_kind.carryL k m i=true.
Proof.
 intros K (Lt & Cap & Sl). pose proof (lin3h78_wide.ap_form _ (lin3e38_lvl.regPL k (S (S i)) ltac:(lia))) as Af. pose proof (lin3h78_wide.toll_form _ (lin3e38_lvl.regPL k (S (S i)) ltac:(lia))) as Tf.
 pose proof (lin3w11_rows.size_pow _ (proj1 (lin3e38_lvl.regPL k (S (S i)) ltac:(lia)))) as Sp. change (PL k (S (S i))) with (lSz k i) in Af,Tf,Sp.
 unfold lin3yb7_w_xy2_kind.carryL,lin3yb7_w_xy2_kind.missN,lin3yb7_w_yb1_ckind.carryN,lin3yb7_w_yb1_ckind.tieN,lin3yb7_w_yb1_ckind.paidN. rewrite Sl,(proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ Lt)).
 assert (Lt2:(lP k i (lU k m i)<tollL (lSz k i))%Z) by (clear - Cap Af Tf Sp;lia). rewrite (proj2 (Z.leb_gt _ _) Lt2),(proj2 (Z.ltb_ge _ _) Cap). reflexivity.
Qed.
Theorem carry_lawC n m b i : 7<=level n -> lin3yb1_kind.row_carry (level n) m i -> (2*lP (level n) i (lU (level n) m i)<=11*4^Z.of_nat (lSz (level n) i))%Z -> ~lin3yb1_kind.row_edge (level n) m i ->
 lin3yb7_w_yb1_kindA.rowLaw n m b (lin3yb7_w_xy2_kind.carryL (level n) m i) i.
Proof. intros K H C E. rewrite (carry_on _ _ _ K H). exact (carry_law n m b i H C E). Qed.
(* WHAT IT OWES TO THE ROW ABOVE *)
Local Notation rowSizes := lin3ex6u_y01h_orbit.rowSizes.
Local Notation rowTies := lin3ex6u_y01h_orbit.rowTies.
Local Notation next_mark := lin3yb7_w_yb1_ckind.next_mark.
Local Notation markR := lin3yb7_w_yb1_kindA.markR.
Section Kind.
Variables (n m c:nat).
Local Notation ka := (level n).
Local Notation M := (level n-6).
Local Notation U := (lU (level n) m).
Local Notation D := (lM (level n) m).
Local Notation h2x := (lin3yb1_date.h2 (level n) m).
Local Notation q2 := (lin3yb1_date.s2 (level n) m).
Local Notation Hf := (lin3yb1_date.hf (level n) m).
Local Notation qf := (lin3yb1_date.sf (level n) m).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation xs j := (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)).
Local Notation Mj := (Mf h2x Hf).
Hypothesis K : 9<=ka<=ka.
Hypothesis Lf : lin3ex6_open.openReady ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Tp : lin3yb1_date.topDatesL ka m.
Hypothesis NT : U 0<m.
Hypothesis CM : c<M.
Hypothesis Sz : rowSizes ka h2x q2 c Hf qf.
Hypothesis Ti : rowTies M c Hf qf.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Let Two := lin3yb7_w_xy1_kind.Two n m c K Lim Tp NT CM.
Let Rect := lin3yb7_w_xy1_kind.Rect n m c K Lf Lim Tp NT CM.
Let low := lin3yb1_kind.low n m K Tp.
Let base2 := lin3yb1_kind.base2 n m K Lim.
(* marker 0 of row j+3 at its deadline when row j+2 has slot 3 and a price up to AP *)
Lemma mark_gen j d r W : j<=M -> sl (U j)=3 -> (lP ka j (U j)<=AP (lSz ka j))%Z -> LvD d -> dlam d=lamT (S j) -> dkap d=kapT ka (S j) -> dP d=PL ka (S (S j)) -> lin3e27_geo.vL (lamT (S j)) (kapT ka (S j)) r=W -> (16336*W=lin3w11_mass.massR ka j)%Z ->
 markR (ds j) (bT j) (D (S j)).
Proof.
 intros J Q3 C11 Dv El Ek Ep B Ma. pose proof (low j ltac:(lia)) as L49.
 destruct (lin3yb1_date.split_date (U j) ltac:(lia)) as (Eu & _). rewrite Q3 in Eu.
 destruct (lin3xg2_rows.coords n j) as (El' & Ek' & Ep'). change (D (S j)) with (thirdLength (U j)). rewrite (lin3i27_grow.baseT_low n d2 ds j).
 assert (E4:U j=4*(thirdLength (U j)+3)) by (unfold thirdDate in Eu;lia). set (t:=thirdLength (U j)+3) in *. replace (thirdLength (U j)) with (t-3) by (unfold t;lia).
 refine (next_mark ka j d r W (ds j) (xs j 0) _ t K7 Dv El Ek Ep B Ma (proj1 (Rect j J)) El' Ek' Ep' (lin3yb7_w_xy1_kind.base_row n m c K Lf Lim Tp NT CM j J) (lin3xg2_rows.row_mass n K j) ltac:(lia) _).
 rewrite (lin3yb1_rect.value_is ka j d r (4*t) (2*t) W Dv El Ek B Ma ltac:(lia)),Ep. unfold lin3yb1_date.lP in C11. rewrite E4 in C11. replace (4*t/2) with (2*t) in C11 by (apply (Nat.div_unique (4*t) 2 (2*t) 0);lia).
 change (PL ka (S (S j))) with (lSz ka j). pose proof (lin3h78_wide.ap_form _ (lin3e38_lvl.regPL ka (S (S j)) ltac:(clear - K7;lia))) as Af. change (PL ka (S (S j))) with (lSz ka j) in Af. pose proof (Z.pow_nonneg 4 (Z.of_nat (lSz ka j)) ltac:(lia)). lia.
Qed.
Lemma mark_row j : j<=M -> sl (U j)=3 -> (lP ka j (U j)<=AP (lSz ka j))%Z -> markR (ds j) (bT j) (D (S j)).
Proof.
 intros J Q3 C11. destruct j as [|i].
 - destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep). exact (mark_gen 0 d2 amK _ J Q3 C11 (proj1 Two) El Ek Ep base2 (lin3x12_line.line_two ka K7)).
 - destruct (lin3xg2_rows.coords n i) as (El & Ek & Ep).
   exact (mark_gen (S i) (ds i) (xs i 0) _ J Q3 C11 (proj1 (Rect i ltac:(lia))) El Ek Ep (lin3yb7_w_xy1_kind.base_row n m c K Lf Lim Tp NT CM i ltac:(lia)) (lin3xg2_rows.row_mass n K i)).
Qed.
Theorem carry_owes i : i+5<=ka -> lin3yb1_kind.row_carry ka m i -> U (S i)<>D (S i) -> lin3yb7_w_yb1_kindA.carryOK n m i.
Proof.
 intros I Rc Ne. assert (H6:S i+5<=ka).
 { destruct (Nat.eq_dec i (ka-5)) as [E|N];[exfalso|lia]. pose proof Tp as Tp1. destruct Tp1 as (_ & _ & _ & _ & E5 & M5). destruct Rc as (L & _). rewrite E in L. lia. }
 unfold lin3yb7_w_yb1_kindA.carryOK. cbv zeta. split;[exact H6|]. split;[exact (proj1 Rc)|]. split;[pose proof (lin3yb1_date.date_dead ka m (S i));lia|].
 exact (mark_row i ltac:(lia) (proj2 (proj2 Rc)) (proj1 (proj2 Rc))).
Qed.
End Kind.
