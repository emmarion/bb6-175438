(* lin3yb7_w_xz0_top (stage lin3xz0): THE CARRYING ROW OF THE LINE UP TO 15 A = 352 X (price about 5.87 X), any table index: the last piece of carry_top.
   top_ready : the word above takes the visit (hit value by lin3xx6_route.hit_bandE, the row's own rectangle, lin3xx7_slot.all_edge);
   top_read  : over 5.5 X the slot's gap is no longer in the short window; it is one gap X <= G <= 64 * 4^(Pnx P), residue 3 (lin3xv7_slot.edge_token), read by lin3xz0_low.gap_low;
   top_kind  : row end with carry, one visit more, the walk at the deadline and one date past it.
   top_law   : row_carry, 15 A <= 352 X, not row_edge -> rowLaw n m b true i.
   carry_all : EVERY row_carry that is not row_edge -> rowLaw n m b (lin3yb7_w_xz0_deep.carryV (level n) m i) i: carries up to 352 X, does not carry above.
   carryV_row  : a flagged row is a row_carry, so lin3yb7_w_xz0_carry.carry_owes gives its carryOK when the row above is not tied;  carryV_same : on a row that is not row_carry the flag is carryL (both false).
   So of the carry gaps only carry_tied is left.
   No level by itself, no cap, no width, no step bound, not a statement that the machine never halts. *)
From L3 Require lin3yb7_ready.
From L3 Require lin3yb7_w_xy1_row lin3yb7_w_xy1_one lin3yb7_w_xy1_orbit lin3yb7_w_xy1_cone lin3yb1_date lin3yb1_four lin3yb1_kind.
From L3 Require lin3xv4_visit lin3xv4_link lin3xw4_visit lin3xw4_link lin3xw4_row lin3xw4_res lin3xw4b_link lin3xw4b_row lin3xv9_deep lin3xu9_cast lin3xu0_row lin3xu2_core lin3xu2_row lin3xu2_seed lin3xy0_link lin3ya8_z_xv4_link lin3e776_enough.
From L3 Require lin3e766_growth lin3e766_turn lin3e732_parent lin3e729_caller lin3e729_row lin3e665_align lin3e305_room lin3i43_root lin3i43_lean lin3i43_rows lin3i37_row lin3e735_plain lin3e725_tag lin3e722_price lin3e716_iter lin3e716_turn lin3exv_edge lin3h78_wide lin3xe3_num lin3e653_find.
From L3 Require lin3ex6u_c_i37_row lin3ex6u_c_i41_prices lin3ex6u_y01h_orbit lin3xs6_z_f10_guard lin3e659_bound lin3e573_order lin3e579_class lin3e579_speed lin3e695_drop lin3e695_turn lin3e318_three lin3e27_geo lin3e38_lvl lin3e38_sz lin3e42_fast lin3e39_inst lin3e227_upper lin3e9_unit lin3x17_row lin3f27_link lin3f56_lean lin3e714_train lin3e664_prefix lin3e664_solid lin3e565_seed lin3e565_tail lin3e772_index lin3e774_residue.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3b2_rle lin3e570_row lin3xy2_tape lin3yb7_w_xy2_rows.
From L3 Require lin3xz0_low lin3yb7_w_xz0_slot lin3yb7_w_xz0_mid lin3yb7_w_xz0_carry lin3yb7_w_xz0_deep lin3xx6_route lin3xx7_slot lin3xv7_slot lin3xd7_spent lin3yb1_carry lin3yb7_w_yb1_bare lin3yb1_paid lin3yb1_crows lin3yb1_again lin3yb7_w_xy2_rows lin3e769_ready lin3e570_slots lin3e582_route lin3e229_hit lin3h32_line lin3xz0_layer lin3xy4_walk lin3yb7_w_xy2_kind lin3yb7_w_yb1_ckind lin3xx7_law lin3xx7_link lin3xx7_strip lin3xx7_read lin3xw4_read lin3yb7_w_xy2_lean lin3yb7_w_yb1_kindA lin3xy0_row lin3yb1_rect lin3w11_rows lin3e39_inst.
Import ListNotations.
Unset Nia Cache.
Unset Lia Cache.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Notation spentMark := lin3exv_edge.spentMark.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation FV := lin3f27_link.FV.
Local Notation rD := lin3xu0_row.rD.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation scale := lin3e774_residue.scale.
Section One.
Variables (n i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q D0 pm:nat).
Local Notation ka := (level n).
Local Notation r := (xs 0).
Local Notation u := (thirdDate h+q).
Local Notation P := (dP d).
Local Notation y := (rowPrice d (xs 0) (thirdDate h+q)).
Hypothesis K : 9<=ka<=ka.
Hypothesis I : i+4<=ka.
Hypothesis El : dlam d=lamT (S i).
Hypothesis Ek : dkap d=kapT ka (S i).
Hypothesis Ep : dP d=PL ka (S (S i)).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Dh : dh d<=4*ka+20.
Hypothesis Mny : (4*dM d<=4^Z.of_nat (dP d))%Z.
Hypothesis Q : q<=3.
Hypothesis Big : lin3yb7_ready.dateOK ka (S i) u.
Hypothesis Zero : (valueAt d r (D0-1) 0<=AP (dP d))%Z.
Hypothesis Upm : S u<pm.
Hypothesis Pm : pm<=D0<=S pm.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Hypothesis Fh : dh d=dh (rD ka i).
Hypothesis Fc : dc d=dc (rD ka i).
Hypothesis Cap : (y<=AP P)%Z.
Hypothesis Hi : (4^Z.of_nat P<=y)%Z.
Hypothesis Edge : (15*chargeAt P y<=352*4^Z.of_nat P)%Z.
Hypothesis Q3 : q=3.
Hypothesis Bw : lin3e27_geo.vL (lamT (S i)) (kapT ka (S i)) r=W.
Hypothesis Mp : (0<W)%Z.
Hypothesis Mid : lin3e774_residue.middle P y -> lin3e774_land.good P (dh d) (lin3e774_residue.startT P y).
Let U13 : 13<=u := lin3yb7_w_xy2_lean.u13 n i h q Big.
Let Viab := lin3yb7_w_xy2_lean.Vi d W xs h q R.
Let Rg := lin3yb7_w_xy2_lean.RA d W xs h q R.
Let Plain := lin3yb7_w_xy2_lean.Pl n i d W xs h q K El Ek Ep R.
Let Marked := lin3yb7_w_xy2_lean.Mk n i d W xs h q El R Co Dh Big.
Let Dur := lin3yb7_w_xy2_lean.Du n i d W xs h q El R Li Co Dh Big.
Let Szs := lin3yb7_w_xy2_lean.sizes d W xs h q R.
Let Clr := lin3yb7_w_xy2_lean.Cl n i d W xs h q K I El Ek Ep R Ra Big.
Local Notation V := (lin3yb1_carry.bareOf d r u h).
Let Lt : S u<D0. Proof. pose proof Pm as A. pose proof Upm as B. clear - A B. lia. Qed.
Let Ev : u mod 2=0. Proof. rewrite Q3. unfold thirdDate. replace (9+4*h+3) with (0+(6+2*h)*2) by (clear;lia). rewrite Nat.Div0.mod_add. reflexivity. Qed.
Let Age : S (dh d)<=lin3e579_speed.speed (S i)*(u-u/2). Proof. exact (lin3yb7_w_xy1_cone.Age n i d h q Dh Big). Qed.
Lemma next_date : (lin3e227_upper.tollL P<=rowPrice d r (S u))%Z /\ exists jT,jT+1<=S u/2 /\ (lin3e227_upper.tollL P<=valueAt d r (S u) jT)%Z.
Proof.
 destruct (lin3yb1_paid.next_paidW ka i d r W u K7 (proj1 R) El Ek Ep Bw Mp ltac:(pose proof U13 as U;clear - U;lia) ltac:(pose proof Hi as A;pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as B;clear - A B;lia)) as (A & _ & B). exact (conj A B).
Qed.
Lemma low_price : (y<lin3e227_upper.tollL P)%Z.
Proof. destruct Szs as (Ap & Sp & _). pose proof (lin3h78_wide.toll_form _ (proj1 Rg)) as Tf. pose proof Cap as C. clear - C Ap Sp Tf. lia. Qed.
Lemma early a : 1<=a<u -> lin3e722_price.earlyPrice P (rowPrice d r a).
Proof. exact (lin3yb7_w_xy2_lean.early n i d W xs h q K El Ek Ep R a). Qed.
Lemma y_mod : (y mod 4=3)%Z.
Proof. exact (lin3e725_tag.plain_digit d r u (u/2) Plain ltac:(pose proof (Nat.Div0.mul_div_le u 2) as A;pose proof U13 as U;clear - A U;lia)). Qed.
Lemma rect3 : lin3x17_row.rowRect d W xs (8+4*h+3) (5+2*h).
Proof. pose proof R as R1. rewrite Q3 in R1. replace ((8+4*h+3)/2) with (5+2*h) in R1 by (apply (Nat.div_unique _ 2 _ 1);clear;lia). exact R1. Qed.
Theorem top_ready : lin3e769_ready.slotReady P y (lin3e570_slots.feeAt d r (thirdDate h)).
Proof.
 pose proof rect3 as R1. pose proof (early (S (thirdDate h)) ltac:(rewrite Q3;clear;lia)) as (B0 & B1 & _). pose proof (early (S (S (thirdDate h))) ltac:(rewrite Q3;clear;lia)) as (C0 & C1 & _).
 pose proof (proj1 Rg) as Rs. pose proof Szs as (_ & Sp & _). pose proof Hi as Lo.
 assert (Bx:(rowPrice d r (S (thirdDate h))<=y)%Z) by (clear - B0 B1 Lo;lia).
 destruct (lin3xx6_route.hit_bandE P _ _ y Rs B0 ltac:(clear - B1;lia) C0 ltac:(clear - C1;lia) Bx Edge) as (H1 & H2).
 unfold lin3e769_ready.slotReady. unfold lin3e570_slots.feeAt. rewrite (lin3e271_full.train_price d _ _ (proj1 R) B0 C0), (lin3e229_hit.hit_closed _ _ _ _ Rs).
 destruct next_date as (_ & jT & Fi). pose proof Age as Ag. rewrite Q3 in Ag,Fi.
 pose proof (lin3yb7_w_yb1_bare.mass_b ka (S i) d W xs h D0 jT K7 ltac:(pose proof I as J;clear - J;lia) Ep R1 Ag ltac:(pose proof Lt as X;rewrite Q3 in X;exact X) Fi) as Mb.
 pose proof (lin3yb7_w_yb1_bare.mass_c ka (S i) d W xs h D0 jT K7 ltac:(pose proof I as J;clear - J;lia) Ep R1 Ag ltac:(pose proof Lt as X;rewrite Q3 in X;exact X) Fi) as Mc.
 assert (Y0:(0<=lin3e229_hit.hitY P (rowPrice d r (S (thirdDate h))) (rowPrice d r (S (S (thirdDate h)))) y)%Z) by (clear - H1;lia).
 destruct (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 R1)))))) (10+4*h) (5+2*h) _ _ y ltac:(clear;lia) Mb Mc Y0) as (a & j & t & Wn).
 exact (lin3xx7_slot.all_edge _ a j t _ Y0 H2 Wn).
Qed.
Theorem top_end : lin3yb1_carry.carryEnd d r h (S u) pm V /\ lin3yb1_again.keepRow d r (S u) pm.
Proof.
 destruct next_date as (Tl & jT & Fi). pose proof top_ready as Rdy. pose proof rect3 as R1. pose proof Age as Ag. pose proof low_price as Lw. pose proof Upm as Um. pose proof Marked as Mk0. pose proof Dur as Du0. pose proof Mid as Md. pose proof Edge as Eg. pose proof Hi as Lo.
 assert (Mk1:lin3e695_turn.markedFrom d r (S u)) by exact (lin3xf4_cut.marked_even d r u Ev Marked).
 rewrite Q3 in *. assert (Ji:S i<=ka) by (pose proof I as J;clear - J;lia).
 assert (Jm:S (thirdDate h+3)<D0) by exact Lt.
 pose proof (lin3yb7_w_yb1_bare.ready_room ka (S i) d W xs h D0 jT K7 Ji Ep R1 Ag Jm Fi) as (_ & Rm). pose proof (lin3yb7_w_yb1_bare.sent_up ka (S i) d W xs h D0 jT K7 Ji El Ep R1 Ag Jm Fi) as Sn.
 destruct (lin3i37_row.turn_atoms d r (S (thirdDate h+3)) (S i) Viab Ra El Li Mk1 Tl) as (Ft & Fo & Du1 & _).
 split.
 - apply (lin3yb1_carry.carry_end d r (S i) pm h);[intros a Ha;apply (lin3yb7_w_yb1_bare.fund d W xs h R1);clear - Ha;lia|exact Viab|exact El|exact Ra|exact Li|exact Du0|exact Du1|exact Um| |exact Tl|exact Ft|exact Fo|exact Mk0].
   exists (lin3e570_slots.savedAt d r (thirdDate h) (lin3e566_stream.rowGap d r h)). split.
   + rewrite <-(lin3i49_form.ret_cut d r h 3 ltac:(lia)). pose proof (lin3e768_prior.phase_three d r (thirdDate h+3)) as Pt.
     assert (Tx:lin3e565_tail.thirdLength (thirdDate h+3)=h) by (unfold lin3e565_tail.thirdLength,thirdDate;symmetry;apply (Nat.div_unique _ _ _ 3);clear;lia).
     cbv zeta in Pt. rewrite Tx in Pt. exact (Pt eq_refl).
   + split;[|split;[exact Lw|split;[exact Rdy|split;[exact Rm|exact Sn]]]]. split;[pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as N0;clear - N0 Lo;lia|]. split;[exact Eg|exact Md].
 - split;[exact Um|]. split;[exact Viab|]. split;[exact Ra|]. split;[exact Li|].
   exact (lin3e716_iter.keep_later d r (S (thirdDate h+3)) _ (S i) Viab El Ra Du1 (Nat.Div0.div_le_upper_bound (S (thirdDate h+3)) 2 (S (thirdDate h+3)) ltac:(clear;lia)) Ft Fo Mk1).
Qed.
(* THE SLOT *)
Theorem top_read mg : lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> lin3xz0_low.slotLow P mg lin3f27_link.FE (lin3e729_slots.slotRuns P V).
Proof.
 intros R0 R1. pose proof (proj2 (proj2 Szs)) as Bg. pose proof Hi as Lo. pose proof (lin3f27_link.p4_nonneg P) as Q0.
 pose proof (lin3xv7_slot.edge_token P _ _ y Rg (proj1 (proj2 Plain)) (early (S (thirdDate h)) ltac:(rewrite Q3;clear;lia)) (early (S (S (thirdDate h))) ltac:(rewrite Q3;clear;lia)) ltac:(pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as N0;clear - N0 Lo;lia) y_mod Edge) as Tk.
 cbv zeta in Tk. destruct Tk as (Gb & Gm). set (g:=lin3e768_pass.backGap P y (lin3e570_slots.feeAt d r (thirdDate h))).
 change (lin3e93_sweep.p4 P<=lin3e257_div.token P y (lin3e570_slots.feeAt d r (thirdDate h))-2<=64*lin3e93_sweep.p4 (Pnx P))%Z in Gb. change ((lin3e257_div.token P y (lin3e570_slots.feeAt d r (thirdDate h))-2) mod 4=3)%Z in Gm.
 assert (Gz:Z.of_N g=(lin3e257_div.token P y (lin3e570_slots.feeAt d r (thirdDate h))-2)%Z) by (unfold g,lin3e768_pass.backGap;clear - Gb Q0;lia).
 assert (Gr:lin3e105_skel.rN g=3) by (unfold lin3e105_skel.rN;rewrite <-Gz in Gm;change 4%Z with (Z.of_N 4) in Gm;rewrite <-N2Z.inj_mod in Gm;clear - Gm;lia).
 exists 1. split;[clear;lia|]. split;[clear;lia|]. intros y0 s Y Lim H.
 exact (lin3xz0_low.gap_low mg P g y0 s R0 R1 ltac:(clear - Bg;lia) Gr ltac:(rewrite Gz;exact Gb) Y Lim H).
Qed.
Let Two5 : S u/2=u/2. Proof. exact (lin3xd7_spent.half_evenS u Ev). Qed.
Lemma top_saved m mg fr lo hi : S u<m -> (valueAt d r (m-1) 0<=AP P)%Z -> lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r (S u) m+4<=lin3e714_train.limit P ->
 lin3ya8_z_xv4_link.walkB mg P (fr,3) (lin3f27_link.FE,3) lo hi (rowGrow d r (S u) m) 1 (runM d r (S u) m V None).
Proof.
 intros Hm Z0 R0 R1 L1 L2. pose proof (lin3yb7_w_xz0_slot.guards_at n i d W xs h q K El Ek Ep R Ra Li Co Dh Mny Big Cap Hi m Hm Z0) as H.
 unfold runM,fromM,slotM. rewrite Two5.
 exact (lin3xz0_low.Saved.saved_low d r u m (proj2 (proj2 Szs)) Plain (lin3yb7_w_xz0_slot.row_okay n i d W xs h q K I El Ek Ep R Ra Li Big) Hm (lin3yb7_w_xy2_lean.mark_pos d xs m ltac:(clear - Hm U13;lia) Z0) (lin3xz0_layer.layers d r u m (S i) H) Ev
  (lin3e729_slots.slotRuns P V) lin3f27_link.FE mg fr lo hi (top_read mg R0 R1) R0 R1 L1 L2).
Qed.
Theorem top_kind : lin3yb1_carry.carryEnd d r h (S u) pm V /\ lin3yb1_again.keepRow d r (S u) pm /\ lin3yb7_w_xy2_rows.linkM false d r (S u) D0 D0 V None (fun _=>lin3f27_link.FE) /\
 ((valueAt d r D0 0<=AP P)%Z \/ spentMark d r D0 -> lin3yb7_w_xy2_rows.linkM true d r (S u) D0 (S D0) V None (fun _=>lin3f27_link.FE)).
Proof.
 destruct top_end as (A & B). split;[exact A|]. split;[exact B|]. split.
 - intros mg fr lo hi Mg _ _ L1 L2. destruct (lin3yb7_w_xy2_lean.rok1 mg Mg) as (R0 & R1). exact (top_saved D0 mg fr lo hi Lt Zero R0 R1 (lin3yb7_w_xy2_lean.floor_low d mg lo L1) L2).
 - intros [Z1|Sp] mg fr lo hi Mg Nf _ L1 L2;destruct (lin3yb7_w_xy2_lean.rok1 mg Mg) as (R0 & R1).
   + refine (top_saved (S D0) mg fr lo hi ltac:(pose proof Lt as X;clear - X;lia) _ R0 R1 (lin3yb7_w_xy2_lean.floor_low d mg lo L1) L2). replace (S D0-1) with D0 by (clear;lia). exact Z1.
   + pose proof (lin3yb7_w_xz0_slot.guards_at n i d W xs h q K El Ek Ep R Ra Li Co Dh Mny Big Cap Hi D0 Lt Zero) as H. pose proof (proj2 (proj2 Szs)) as Bg.
     assert (Au:(11*4^Z.of_nat P<=2*AP P)%Z) by (rewrite Ep;exact (lin3yb1_four.room_ap ka i K7)).
     assert (T0:(0<=lin3e227_upper.tollL P)%Z) by (pose proof (lin3h78_wide.toll_form _ (proj1 Rg)) as Tf;destruct Szs as (_ & Sp1 & _);clear - Tf Sp1;lia).
     pose proof (lin3e766_growth.restart_visits d r (S i) u Viab El Ra Dur Marked (lin3yb7_w_xz0_slot.money d W xs h q R Mny Hi) (D0-S u)) as (_ & _ & _ & Dg & _). replace (S u+(D0-S u)) with D0 in Dg by (pose proof Lt as X;clear - X;lia).
     unfold runM,fromM,slotM. rewrite Two5.
     exact (lin3xz0_low.Gone.gone_low d r u D0 Bg Plain Ra Li ltac:(clear - U13;lia) Ev Lt Clr (lin3xz0_layer.layers d r u D0 (S i) H) Sp (lin3yb7_w_xy2_lean.two_marks d r D0 ltac:(pose proof Lt as X;clear - X U13;lia) Au Sp) Dg T0
       (lin3e729_slots.slotRuns P V) _ mg fr lo hi (top_read mg R0 R1) R0 R1 (Nf eq_refl) (lin3yb7_w_xy2_lean.floor_low d mg lo L1) L2).
Qed.
End One.
Theorem top_law n m b i : lin3yb1_kind.row_carry (level n) m i -> (4^Z.of_nat (lin3yb1_date.lSz (level n) i)<=lin3yb1_date.lP (level n) i (lin3yb1_date.lU (level n) m i))%Z -> (15*chargeAt (lin3yb1_date.lSz (level n) i) (lin3yb1_date.lP (level n) i (lin3yb1_date.lU (level n) m i))<=352*4^Z.of_nat (lin3yb1_date.lSz (level n) i))%Z -> ~lin3yb1_kind.row_edge (level n) m i -> lin3yb7_w_yb1_kindA.rowLaw n m b true i.
Proof.
 intros (Lt & Cap & Sl) Lo Edge Ne d W xs pm F. set (ka:=level n) in *. set (u:=lin3yb1_date.lU ka m i) in *. set (D:=lin3yb1_date.lM ka m i) in *.
 unfold lin3yb7_w_yb1_kindA.rowFacts in F. cbv zeta in F. fold ka in F. fold u in F. fold D in F.
 destruct F as ((K & I) & (El & Ek & Ep) & R & (Ra & Li & Co) & (Dh & Mny) & (Bw & Ma) & (U9 & Big) & Zero & (Up & Pm) & _ & _ & Dk).
 assert (Fh:dh d=dh (rD ka i)) by tauto. assert (Fc:dc d=dc (rD ka i)) by tauto. clear Dk.
 destruct (lin3yb1_date.split_date u U9) as (Eu & Q). assert (Eu':thirdDate (lin3e565_tail.thirdLength u)+lin3yb1_date.sl u=u) by (symmetry;exact Eu). pose proof (eq_ind_r (fun v=>lin3yb7_ready.dateOK (level n) (S i) v) Big Eu') as BigT.
 assert (Eg:u+2<D) by (destruct (le_lt_dec D (u+2)) as [E|E];[exfalso;apply Ne;exact (conj Lt (conj Cap E))|exact E]).
 assert (Pr:rowPrice d (xs 0) u=lin3yb1_date.lP ka i u).
 { change (valueAt d (xs 0) u (u/2)=lin3yb1_date.lP ka i u). exact (lin3yb1_rect.value_is ka i d (xs 0) u (u/2) W (proj1 R) El Ek Bw Ma ltac:(apply Nat.Div0.div_le_upper_bound;lia)). }
 assert (Sz:dP d=lin3yb1_date.lSz ka i) by exact Ep.
 assert (Mp0:(0<W)%Z) by (pose proof (lin3w11_mass.massR_pos ka i ltac:(clear - K;lia));lia).
 pose proof (lin3yb7_w_xy2_lean.wind n i d W xs (lin3e565_tail.thirdLength u) (lin3yb1_date.sl u) K I El Ep R Co Dh BigT Fh Fc) as Wd. rewrite Eu' in Wd.
 rewrite <-Pr,<-Sz in Cap,Lo,Edge. assert (Upm:S u<pm) by lia.
 pose proof (top_kind n i d W xs (lin3e565_tail.thirdLength u) (lin3yb1_date.sl u) D pm K I El Ek Ep R Ra Li Co Dh Mny Q BigT Zero) as G. rewrite Eu' in G.
 destruct (G Upm Pm Fh Cap Lo Edge Sl Bw Mp0 (lin3yb7_w_xz0_mid.middle_good _ _ _ Wd)) as (A & B & C & E).
 exists (S u),(lin3yb1_carry.bareOf d (xs 0) u (lin3e565_tail.thirdLength u)),(@None (list run->list run)),(fun _:lin3f27_link.front=>lin3f27_link.FE).
 split;[exact (conj A eq_refl)|]. split;[exact B|]. split;[intros _;exact C|]. split;[intros _ Mk _;exact (E Mk)|]. split;[lia|intros _ fr;discriminate].
Qed.
(* ALL CARRYING ROWS *)
Theorem carry_all n m b i : 7<=level n -> lin3yb1_kind.row_carry (level n) m i -> ~lin3yb1_kind.row_edge (level n) m i -> lin3yb7_w_yb1_kindA.rowLaw n m b (lin3yb7_w_xz0_deep.carryV (level n) m i) i.
Proof.
 intros K H E. set (X:=(4^Z.of_nat (lin3yb1_date.lSz (level n) i))%Z). set (y:=lin3yb1_date.lP (level n) i (lin3yb1_date.lU (level n) m i)). set (A:=chargeAt (lin3yb1_date.lSz (level n) i) y).
 destruct (Z_lt_ge_dec (352*X) (15*A)) as [G|G];[exact (lin3yb7_w_xz0_deep.deep_lawV n m b i H G E)|].
 assert (F:lin3yb7_w_xz0_deep.carryV (level n) m i=true). { unfold lin3yb7_w_xz0_deep.carryV. rewrite (lin3yb7_w_xz0_carry.carry_on _ _ _ K H). apply Z.leb_le. unfold A,X,y in G. lia. }
 rewrite F. destruct (Z_lt_ge_dec (11*X) (2*y)) as [T|T].
 - assert (X0:(0<=X)%Z) by (apply Z.pow_nonneg;lia). exact (top_law n m b i H ltac:(unfold X,y in *;lia) ltac:(unfold A,X,y in G;lia) E).
 - exact (lin3yb7_w_xz0_carry.carry_law n m b i H ltac:(unfold X,y in T;lia) E).
Qed.
(* THE FLAG FOR A LEVEL THEOREM: FlagF of lin3yb7_w_yb1_lineF, and the rows that do not carry *)
Theorem carryL_row k m i : lin3yb7_w_xy2_kind.carryL k m i=true -> lin3yb1_kind.row_carry k m i.
Proof.
 intros C. unfold lin3yb7_w_xy2_kind.carryL in C. apply andb_prop in C as [C Nm]. apply negb_true_iff in Nm. unfold lin3yb7_w_yb1_ckind.carryN,lin3yb7_w_yb1_ckind.tieN,lin3yb7_w_yb1_ckind.paidN in C. apply andb_prop in C as [C Q3]. apply andb_prop in C as [T Pb]. apply Nat.eqb_eq in Q3. apply negb_true_iff in T,Pb. apply Nat.eqb_neq in T. apply Z.leb_gt in Pb.
 assert (Ltd:lin3yb1_date.lU k m i<lin3yb1_date.lM k m i) by (pose proof (lin3yb1_date.date_dead k m i);lia). split;[exact Ltd|]. split;[|exact Q3].
 destruct (Z_lt_ge_dec (AP (lin3yb1_date.lSz k i)) (lin3yb1_date.lP k i (lin3yb1_date.lU k m i))) as [A|A];[exfalso;apply (lin3yb7_w_xy2_kind.miss_false _ _ _ Nm);split;[exact Ltd|lia]|lia].
Qed.
Theorem carryV_row k m i : lin3yb7_w_xz0_deep.carryV k m i=true -> lin3yb1_kind.row_carry k m i /\ (15*chargeAt (lin3yb1_date.lSz k i) (lin3yb1_date.lP k i (lin3yb1_date.lU k m i))<=352*4^Z.of_nat (lin3yb1_date.lSz k i))%Z.
Proof. intro H. unfold lin3yb7_w_xz0_deep.carryV in H. apply andb_prop in H as [A B]. split;[exact (carryL_row _ _ _ A)|apply Z.leb_le;exact B]. Qed.
Theorem carryV_same k m i : ~lin3yb1_kind.row_carry k m i -> lin3yb7_w_xz0_deep.carryV k m i=lin3yb7_w_xy2_kind.carryL k m i.
Proof. intro N. unfold lin3yb7_w_xz0_deep.carryV. destruct (lin3yb7_w_xy2_kind.carryL k m i) eqn:E;[exfalso;exact (N (carryL_row _ _ _ E))|reflexivity]. Qed.
