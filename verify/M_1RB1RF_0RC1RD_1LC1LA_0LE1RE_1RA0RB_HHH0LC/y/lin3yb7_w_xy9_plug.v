(* lin3yb7_w_xy9_plug (stage lin3xy9), written by work/lin3xy9/gen_plug.py: THE FOUR PREMISES OF lin3yb7_w_yb1_lineF.offF FOR THE FLAG lin3yb7_w_xz0_deep.carryV, WITH THE ROW TWO DATES BEFORE ITS DEADLINE GONE FROM THE ROW GAPS.
   carry_law2, deep_law2, top_law2 : lin3xz0's three laws of the carrying row at deadline = date + 2, row three and up;  carry_all2 : every row_carry there, with carryV.
   two_lawV : lin3yb7_w_xy9_edge.two_law with carryV and without its premise ~carry_top.   edge_lawV : the same for lin3yb1_kind.row_edge.
   rowGapY k m i = lin3yb7_w_xy9_edge.restAt, belowGone (marker 0 spent over a carrying row), nearRow (the one question: deadline = date + 1, price < toll), row two unpaid within two dates, carry_tied.
   lawY, flagY, tiedY, goneY : LawF, FlagF, TiedF, GoneF.   gapY_line : at m = rootM k, k >= 9, row two is out and the near row carries the bounds of lin3xy9_far.nearAt.   No cover, no level theorem, no step bound. *)
From L3 Require lin3yb7_ready.
From L3 Require lin3yb7_w_xy9_two lin3yb7_w_xy9_edge lin3xy9_far lin3yb7_w_yb1_kind9 lin3yb7_w_xz0_flag lin3yb7_w_xz0_top lin3yb7_w_xz0_deep lin3yb1_own.
From L3 Require lin3yb7_w_xy1_row lin3yb7_w_xy1_one lin3yb7_w_xy1_orbit lin3yb7_w_xy1_cone lin3yb1_date lin3yb1_four lin3yb1_kind.
From L3 Require lin3xv4_visit lin3xv4_link lin3xw4_visit lin3xw4_link lin3xw4_row lin3xw4_res lin3xw4b_link lin3xw4b_row lin3xv9_deep lin3xu9_cast lin3xu0_row lin3xu2_core lin3xu2_row lin3xu2_seed lin3xy0_link lin3ya8_z_xv4_link lin3e776_enough.
From L3 Require lin3e766_growth lin3e766_turn lin3e732_parent lin3e729_caller lin3e729_row lin3e665_align lin3e305_room lin3i43_root lin3i43_lean lin3i43_rows lin3i37_row lin3e735_plain lin3e725_tag lin3e722_price lin3e716_iter lin3e716_turn lin3exv_edge lin3h78_wide lin3xe3_num lin3e653_find.
From L3 Require lin3ex6u_c_i37_row lin3ex6u_c_i41_prices lin3ex6u_y01h_orbit lin3xs6_z_f10_guard lin3e659_bound lin3e573_order lin3e579_class lin3e579_speed lin3e695_drop lin3e695_turn lin3e318_three lin3e27_geo lin3e38_lvl lin3e38_sz lin3e42_fast lin3e39_inst lin3e227_upper lin3e9_unit lin3x17_row lin3f27_link lin3f56_lean lin3e714_train lin3e664_prefix lin3e664_solid lin3e565_seed lin3e565_tail lin3e772_index lin3e774_residue.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3b2_rle lin3e570_row lin3xy2_tape lin3yb7_w_xy2_rows.
From L3 Require lin3yb7_w_xz0_high lin3yb7_w_xz0_slot lin3yb7_w_xz0_cell lin3yb7_w_xz0_carry lin3xy4_cell lin3yb7_w_xy2_kind lin3yb7_w_yb1_ckind lin3xx7_law lin3xx7_link lin3xx7_strip lin3xx7_read lin3xw4_read lin3yb7_w_xy2_lean lin3yb7_w_yb1_kindA lin3xy0_row lin3yb1_rect lin3w11_rows lin3e39_inst.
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
From L3 Require lin3yb7_w_xz0_deep.
Theorem deep_law2 n m b i : lin3yb1_kind.row_carry (level n) m i -> (352*4^Z.of_nat (lin3yb1_date.lSz (level n) i)<15*chargeAt (lin3yb1_date.lSz (level n) i) (lin3yb1_date.lP (level n) i (lin3yb1_date.lU (level n) m i)))%Z -> 1<=i -> lin3yb1_date.lM (level n) m i=lin3yb1_date.lU (level n) m i+2 -> lin3yb7_w_yb1_kindA.rowLaw n m b false i.
Proof.
 intros (Lt & Cap & Sl) Hi I1 Ed d W xs pm F. set (ka:=level n) in *. set (u:=lin3yb1_date.lU ka m i) in *. set (D:=lin3yb1_date.lM ka m i) in *.
 unfold lin3yb7_w_yb1_kindA.rowFacts in F. cbv zeta in F. fold ka in F. fold u in F. fold D in F.
 destruct F as ((K & I) & (El & Ek & Ep) & R & (Ra & Li & Co) & (Dh & Mny) & (Bw & Ma) & (U9 & Big) & Zero & (Up & Pm) & _ & _ & Dk0).
 destruct Dk0 as (Dk & Pd). specialize (Pd I1). fold D in Pd. assert (Upm:S u<pm) by (fold u D in Ed;lia).
 assert (Fh:dh d=dh (rD ka i)) by tauto. assert (Fc:dc d=dc (rD ka i)) by tauto. clear Dk.
 destruct (lin3yb1_date.split_date u U9) as (Eu & Q). assert (Eu':thirdDate (lin3e565_tail.thirdLength u)+lin3yb1_date.sl u=u) by (symmetry;exact Eu). pose proof (eq_ind_r (fun v=>lin3yb7_ready.dateOK (level n) (S i) v) Big Eu') as BigT.
 assert (Eg:u+2<=D) by (fold u D in Ed;lia).
 assert (Pr:rowPrice d (xs 0) u=lin3yb1_date.lP ka i u).
 { change (valueAt d (xs 0) u (u/2)=lin3yb1_date.lP ka i u). exact (lin3yb1_rect.value_is ka i d (xs 0) u (u/2) W (proj1 R) El Ek Bw Ma ltac:(apply Nat.Div0.div_le_upper_bound;lia)). }
 assert (Sz:dP d=lin3yb1_date.lSz ka i) by exact Ep.
 assert (M0:u mod 4=0). { rewrite Eu,Sl. unfold lin3e565_seed.thirdDate. replace (9+4*lin3e565_tail.thirdLength u+3) with (0+(3+lin3e565_tail.thirdLength u)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity. }
 assert (M2:u mod 2=0) by (clear - M0;pose proof (Nat.div_mod_eq u 4);pose proof (Nat.div_mod_eq u 2);pose proof (Nat.mod_upper_bound u 2 ltac:(discriminate));lia).
 rewrite <-Pr,<-Sz in Cap,Hi.
 assert (G:exists o f,lin3yb7_w_xy2_lean.leanGives d xs (lin3e565_tail.thirdLength u) (lin3yb1_date.sl u) D pm o f ((valueAt d (xs 0%nat) D 0<=AP (dP d))%Z \/ spentMark d (xs 0) D)).
 { pose proof (lin3yb7_w_xz0_deep.room_kind n i d W xs (lin3e565_tail.thirdLength u) (lin3yb1_date.sl u) D pm K I El Ek Ep R Ra Li Co Dh Mny Q BigT Zero) as G1. pose proof (lin3yb7_w_xz0_deep.cell_kind n i d W xs (lin3e565_tail.thirdLength u) (lin3yb1_date.sl u) D pm K I El Ek Ep R Ra Li Co Dh Mny Q BigT Zero) as G2.
   pose proof (lin3yb7_w_xz0_deep.deep_cases d W xs (lin3e565_tail.thirdLength u) (lin3yb1_date.sl u) R) as Dc. rewrite Eu' in G1,G2,Dc.
   destruct (Dc Cap) as [Rm|(L1 & L2)];do 2 eexists;[exact (G1 Upm Pm Fh Fc M2 Cap Hi Rm)|exact (G2 Upm Pm Fh Fc M2 Cap Hi Sl M0 L1 L2)]. }
 destruct G as (o & f & G). destruct (G (returnFields d (xs 0) u)) as (A & B & C & E). rewrite Eu' in A,B,C,E.
 exists u,(returnFields d (xs 0) u),(Some o),(fun _:lin3f27_link.front=>f). split;[exact A|]. split;[exact B|]. split;[intros _;exact C|]. split;[intros _ Mk _;exact (E Mk)|]. split;[lia|discriminate].
Qed.
From L3 Require lin3xz0_low lin3yb7_w_xz0_slot lin3yb7_w_xz0_mid lin3yb7_w_xz0_carry lin3yb7_w_xz0_deep lin3xx6_route lin3xx7_slot lin3xv7_slot lin3xd7_spent lin3yb1_carry lin3yb7_w_yb1_bare lin3yb1_paid lin3yb1_crows lin3yb1_again lin3yb7_w_xy2_rows lin3e769_ready lin3e570_slots lin3e582_route lin3e229_hit lin3h32_line lin3xz0_layer lin3xy4_walk lin3yb7_w_xy2_kind lin3yb7_w_yb1_ckind lin3xx7_law lin3xx7_link lin3xx7_strip lin3xx7_read lin3xw4_read lin3yb7_w_xy2_lean lin3yb7_w_yb1_kindA lin3xy0_row lin3yb1_rect lin3w11_rows lin3e39_inst.
Theorem top_law2 n m b i : lin3yb1_kind.row_carry (level n) m i -> (4^Z.of_nat (lin3yb1_date.lSz (level n) i)<=lin3yb1_date.lP (level n) i (lin3yb1_date.lU (level n) m i))%Z -> (15*chargeAt (lin3yb1_date.lSz (level n) i) (lin3yb1_date.lP (level n) i (lin3yb1_date.lU (level n) m i))<=352*4^Z.of_nat (lin3yb1_date.lSz (level n) i))%Z -> 1<=i -> lin3yb1_date.lM (level n) m i=lin3yb1_date.lU (level n) m i+2 -> lin3yb7_w_yb1_kindA.rowLaw n m b true i.
Proof.
 intros (Lt & Cap & Sl) Lo Edge I1 Ed d W xs pm F. set (ka:=level n) in *. set (u:=lin3yb1_date.lU ka m i) in *. set (D:=lin3yb1_date.lM ka m i) in *.
 unfold lin3yb7_w_yb1_kindA.rowFacts in F. cbv zeta in F. fold ka in F. fold u in F. fold D in F.
 destruct F as ((K & I) & (El & Ek & Ep) & R & (Ra & Li & Co) & (Dh & Mny) & (Bw & Ma) & (U9 & Big) & Zero & (Up & Pm) & _ & _ & Dk0).
 destruct Dk0 as (Dk & Pd). specialize (Pd I1). fold D in Pd. assert (Upm:S u<pm) by (fold u D in Ed;lia).
 assert (Fh:dh d=dh (rD ka i)) by tauto. assert (Fc:dc d=dc (rD ka i)) by tauto. clear Dk.
 destruct (lin3yb1_date.split_date u U9) as (Eu & Q). assert (Eu':thirdDate (lin3e565_tail.thirdLength u)+lin3yb1_date.sl u=u) by (symmetry;exact Eu). pose proof (eq_ind_r (fun v=>lin3yb7_ready.dateOK (level n) (S i) v) Big Eu') as BigT.
 assert (Eg:u+2<=D) by (fold u D in Ed;lia).
 assert (Pr:rowPrice d (xs 0) u=lin3yb1_date.lP ka i u).
 { change (valueAt d (xs 0) u (u/2)=lin3yb1_date.lP ka i u). exact (lin3yb1_rect.value_is ka i d (xs 0) u (u/2) W (proj1 R) El Ek Bw Ma ltac:(apply Nat.Div0.div_le_upper_bound;lia)). }
 assert (Sz:dP d=lin3yb1_date.lSz ka i) by exact Ep.
 assert (Mp0:(0<W)%Z) by (pose proof (lin3w11_mass.massR_pos ka i ltac:(clear - K;lia));lia).
 pose proof (lin3yb7_w_xy2_lean.wind n i d W xs (lin3e565_tail.thirdLength u) (lin3yb1_date.sl u) K I El Ep R Co Dh BigT Fh Fc) as Wd. rewrite Eu' in Wd.
 rewrite <-Pr,<-Sz in Cap,Lo,Edge.
 pose proof (lin3yb7_w_xz0_top.top_kind n i d W xs (lin3e565_tail.thirdLength u) (lin3yb1_date.sl u) D pm K I El Ek Ep R Ra Li Co Dh Mny Q BigT Zero) as G. rewrite Eu' in G.
 destruct (G Upm Pm Fh Cap Lo Edge Sl Bw Mp0 (lin3yb7_w_xz0_mid.middle_good _ _ _ Wd)) as (A & B & C & E).
 exists (S u),(lin3yb1_carry.bareOf d (xs 0) u (lin3e565_tail.thirdLength u)),(@None (list run->list run)),(fun _:lin3f27_link.front=>lin3f27_link.FE).
 split;[exact (conj A eq_refl)|]. split;[exact B|]. split;[intros _;exact C|]. split;[intros _ Mk _;exact (E Mk)|]. split;[lia|intros _ fr;discriminate].
Qed.
From L3 Require lin3yb1_carry lin3yb7_w_yb1_bare lin3yb1_crows lin3x71_child lin3x34_cap lin3x34_four lin3x17_hit lin3e534_size lin3e582_route lin3e575_gate lin3e769_ready lin3e229_hit lin3h32_line lin3h30_ladder lin3xt3_lcut lin3xt3_lrows lin3xt3_lorbit lin3ya8_z_xt3_lfree lin3ya8_z_xt0_line lin3exv_edge.
From L3 Require lin3yb1_kind lin3yb1_four lin3yb1_again lin3yb1_rows2 lin3yb1_own lin3yb1_root.
From L3 Require lin3e227_relay lin3e27_geo lin3e38_lvl lin3e40_w4 lin3e227_upper lin3e9_unit lin3e318_three lin3e39_inst lin3e41_fin lin3e41_tow lin3e565_seed lin3e565_tail lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e579_speed lin3e695_drop lin3e774_land lin3e774_residue lin3e774_third lin3e786_good lin3e772_index lin3ex6_open lin3ex6u_c_i40_toll lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3h05_origin lin3h17_e546_gate lin3h22_values lin3h32_rows lin3h36_four lin3h68_price lin3i27_grow lin3i31_tower lin3i37_inst lin3i37_row lin3i38_kept lin3i43_cut lin3i43_rows lin3w11_mass lin3w11_rows lin3x12_guard lin3x12_line lin3x17_row lin3x20_guard lin3xg2_orbit lin3xg2_row lin3xg2_rows lin3xk4_rows lin3xs6_z_xk4_kind lin3xs6_z_xg2_kind lin3xs6_z_f10_guard lin3xt3_lcut lin3xt3_lorbit lin3xt3_lrows lin3ya8_z_xt0_lkind lin3ya8_z_xt0_line lin3ya8_z_xt3_lfree lin3ya3_rows lin3xg2_free lin3xv6_kind lin3e304_many lin3e555_order lin3ya7_rest lin3e257_budget lin3h36_four
  lin3yb1_date lin3yb1_rect lin3yb1_zero lin3yb1_paid.
From L3 Require Import lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3e35_kap.
From L3 Require lin3yb7_w_xy1_row lin3yb7_w_xy1_one lin3yb7_w_xy1_orbit.
From L3 Require lin3xx7_slot lin3e581_paid lin3e229_hit lin3yb7_w_yb1_ckind lin3yb1_kind lin3yb7_w_xy1_kind lin3xg2_rows lin3yb7_w_xy1_cone lin3yb7_w_xy2_lean lin3yb7_w_xy2_kind lin3xu2_seed lin3e774_clock lin3e775_seed lin3yb7_w_yb1_kindA lin3yb7_w_xz0_mid lin3yb1_carry lin3e582_route lin3h32_line lin3xu0_row lin3w11_mass lin3yb1_paid.
From L3 Require Import lin3xy2_tape lin3yb7_w_xy2_rows lin3yb7_w_xz0_mid.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation threshold := lin3e304_many.threshold.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lP := lin3yb1_date.lP.
Local Notation lG := lin3yb1_date.lG.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation sl := lin3yb1_date.sl.
Local Notation rowGap := lin3yb1_kind.rowGap.
Local Notation linkC := lin3yb1_crows.linkC.
Local Notation keepRow := lin3yb1_again.keepRow.
Local Notation rowEnd := lin3ya3_rows.rowEnd.
Local Notation FE := lin3f27_link.FE.
Theorem carry_law2 n m b i : lin3yb1_kind.row_carry (level n) m i -> (2*lP (level n) i (lU (level n) m i)<=11*4^Z.of_nat (lSz (level n) i))%Z -> 1<=i -> lin3yb1_date.lM (level n) m i=lin3yb1_date.lU (level n) m i+2 ->
 lin3yb7_w_yb1_kindA.rowLaw n m b true i.
Proof.
 intros (Lt & Cap & Sl) C11 I1 Ed d W xs pm F. set (ka:=level n) in *. set (u:=lU ka m i) in *. set (D:=lM ka m i) in *.
 unfold lin3yb7_w_yb1_kindA.rowFacts in F. cbv zeta in F. fold ka in F. fold u in F. fold D in F.
 destruct F as ((K & I) & (El & Ek & Ep) & R & (Ra & Li & Co) & (Dh & Mny) & (Bw & Ma) & (U9 & Big) & Zero & (Up & Pm) & _ & _ & Dk0).
 destruct Dk0 as (Dk & Pd). specialize (Pd I1). fold D in Pd. assert (Upm:S u<pm) by (fold u D in Ed;lia).
 assert (Fh:dh d=dh (lin3xu0_row.rD ka i)) by tauto. assert (Fc:dc d=dc (lin3xu0_row.rD ka i)) by tauto. clear Dk.
 destruct (lin3yb1_date.split_date u U9) as (Eu & Q). assert (Eu':thirdDate (thirdLength u)+sl u=u) by (symmetry;exact Eu). pose proof (eq_ind_r (fun v=>lin3yb7_ready.dateOK (level n) (S i) v) Big Eu') as BigT.
 assert (Eg:u+2<=D) by (fold u D in Ed;lia).
 assert (Mp0:(0<W)%Z) by (pose proof (lin3w11_mass.massR_pos ka i ltac:(clear - K;lia));lia).
 assert (Pr:rowPrice d (xs 0) u=lP ka i u).
 { change (valueAt d (xs 0) u (u/2)=lP ka i u). exact (lin3yb1_rect.value_is ka i d (xs 0) u (u/2) W (proj1 R) El Ek Bw Ma ltac:(apply Nat.Div0.div_le_upper_bound;lia)). }
 assert (Sz:dP d=lSz ka i) by exact Ep.
 assert (V8:(4^Z.of_nat (dP d)<=8*rowPrice d (xs 0%nat) u)%Z).
 { rewrite Pr,Sz. destruct (proj1 (proj2 (lin3yb1_date.date_line ka m i))) as [E|E];[fold u in E;lia|]. exact (lin3yb1_kind.eighth _ (lin3yb1_date.lCeil ka i) _ (lin3w11_rows.size_ge ka i ltac:(clear - K;lia)) eq_refl E). }
 pose proof (lin3yb7_w_xy2_lean.wind n i d W xs (thirdLength u) (sl u) K I El Ep R Co Dh BigT Fh Fc) as Wd. rewrite Eu' in Wd.
 destruct (lin3yb7_w_xy2_lean.sizes d W xs (thirdLength u) (sl u) R) as (Fa & Sp & _). pose proof (lin3h78_wide.toll_form _ (proj1 (lin3yb7_w_xy2_lean.RA d W xs (thirdLength u) (sl u) R))) as Ft.
 rewrite <-Pr,<-Sz in Cap,C11.
 pose proof (lin3yb7_w_xy9_two.carry_kind2 n i d W xs (thirdLength u) (sl u) D pm K ltac:(clear - I;lia) El Ek Ep R Ra Li Co Dh Mny Bw Mp0 Q BigT Zero) as G. rewrite Eu' in G.
 destruct (G Upm Pm V8 Eg ltac:(clear - Cap Fa Ft Sp;lia) Sl Cap C11 (middle_good _ _ _ Wd) (or_intror (fun b0 c0=>lin3yb7_w_xz0_carry.edge_ready d W xs _ _ (thirdLength u) b0 c0 _ R))) as (A & B & C & E).
 exists (S u),(lin3yb1_carry.bareOf d (xs 0) u (thirdLength u)),(@None (list lin3b2_rle.run->list lin3b2_rle.run)),(fun _:lin3f27_link.front=>FE).
 split;[exact (conj A eq_refl)|]. split;[exact B|]. split;[intro Rm;exact (link_plain _ _ _ _ _ _ _ _ C Rm)|]. split;[intros _ Mk Rm;exact (link_plain _ _ _ _ _ _ _ _ (E Mk) Rm)|]. split;[lia|intros _ fr;discriminate].
Qed.

Local Notation carryV := lin3yb7_w_xz0_deep.carryV.
Local Notation row_carry := lin3yb1_kind.row_carry.
Local Notation row_edge := lin3yb1_kind.row_edge.
Local Notation rowLaw := lin3yb7_w_yb1_kindA.rowLaw.
Local Notation goneAt := lin3yb7_w_yb1_kind9.goneAt.
Theorem carry_all2 n m b i : 7<=level n -> row_carry (level n) m i -> 1<=i -> lM (level n) m i=lU (level n) m i+2 -> rowLaw n m b (carryV (level n) m i) i.
Proof.
 intros K H I1 E. set (X:=(4^Z.of_nat (lSz (level n) i))%Z). set (y:=lP (level n) i (lU (level n) m i)). set (A:=chargeAt (lSz (level n) i) y).
 destruct (Z_lt_ge_dec (352*X) (15*A)) as [G|G].
 - unfold lin3yb7_w_xz0_deep.carryV. unfold A,X,y in G. rewrite (proj2 (Z.leb_gt _ _) G),andb_false_r. exact (deep_law2 n m b i H G I1 E).
 - assert (F:carryV (level n) m i=true). { unfold lin3yb7_w_xz0_deep.carryV. rewrite (lin3yb7_w_xz0_carry.carry_on _ _ _ K H). apply Z.leb_le. unfold A,X,y in G. lia. }
   rewrite F. destruct (Z_lt_ge_dec (11*X) (2*y)) as [T|T].
   + assert (X0:(0<=X)%Z) by (apply Z.pow_nonneg;lia). exact (top_law2 n m b i H ltac:(unfold X,y in *;lia) ltac:(unfold A,X,y in G;lia) I1 E).
   + exact (carry_law2 n m b i H ltac:(unfold X,y in T;lia) I1 E).
Qed.
Lemma carry_dec k m i : {row_carry k m i}+{~row_carry k m i}.
Proof.
 unfold lin3yb1_kind.row_carry. destruct (lt_dec (lU k m i) (lM k m i)) as [A|A];[|right;tauto]. destruct (Z_le_dec (lP k i (lU k m i)) (AP (lSz k i))) as [B|B];[|right;tauto].
 destruct (Nat.eq_dec (sl (lU k m i)) 3) as [C|C];[left;tauto|right;tauto].
Qed.
Theorem two_lawV n m b i : 7<=level n -> 1<=i -> lM (level n) m i=lU (level n) m i+2 -> ~lin3yb7_w_xy9_edge.restAt (level n) m i -> (b=true -> ~goneAt (level n) m i) -> rowLaw n m b (carryV (level n) m i) i.
Proof.
 intros K I1 E NR Gn. destruct (carry_dec (level n) m i) as [Rc|Nc];[exact (carry_all2 n m b i K Rc I1 E)|]. rewrite (lin3yb7_w_xz0_top.carryV_same _ _ _ Nc).
 apply lin3yb7_w_xy9_edge.two_law;[exact I1|exact E|exact NR| |exact Gn]. intro T. exact (Nc (proj1 T)).
Qed.
Theorem edge_lawV n m b i : 7<=level n -> 1<=i -> row_edge (level n) m i -> S (lU (level n) m i)<>lM (level n) m i -> rowLaw n m b (carryV (level n) m i) i.
Proof.
 intros K I1 (Lt & Cap & Ed) Nn. apply two_lawV;[exact K|exact I1|lia| |].
 - intros ((_ & A & _) & _). lia.
 - intros _ ((_ & A & _) & _). lia.
Qed.
(* THE ROW GAPS THAT STAY *)
Definition belowGone (k m i:nat) : Prop := (exists j,i=S j /\ lin3yb7_w_yb1_ckind.carryN k m j=true) /\ goneAt k m i.
Definition nearGap (k m i:nat) : Prop := lin3xy9_far.nearRow (lU k m i) (lM k m i) (lP k i (lU k m i)) (tollL (lSz k i)).
Definition twoNear (k m i:nat) : Prop := i=0 /\ lU k m i<lM k m i<=lU k m i+2 /\ (lP k i (lU k m i)<tollL (lSz k i))%Z.
Definition rowGapY (k m i:nat) : Prop := lin3yb7_w_xy9_edge.restAt k m i \/ belowGone k m i \/ nearGap k m i \/ twoNear k m i \/ lin3yb7_w_yb1_ckind.carry_tied k m i.
Theorem lawY n m b i : 9<=level n -> i+5<=level n -> ~rowGapY (level n) m i -> (b=true -> ~goneAt (level n) m i) -> lU (level n) m i<lM (level n) m i -> rowLaw n m b (carryV (level n) m i) i.
Proof.
 intros K9 I5 NG Gn Lt. set (k:=level n) in *. assert (Tl:(AP (lSz k i)<tollL (lSz k i))%Z) by (apply lin3xy9_far.ap_toll;lia).
 destruct (Z_lt_ge_dec (lP k i (lU k m i)) (tollL (lSz k i))) as [Un|Pd].
 - destruct (Nat.eq_dec (S (lU k m i)) (lM k m i)) as [E1|E1];[exfalso;apply NG;do 2 right;left;exact (conj E1 Un)|].
   destruct (Nat.eq_dec (lM k m i) (lU k m i+2)) as [E2|E2].
   + destruct (Nat.eq_dec i 0) as [I0|I0];[exfalso;apply NG;do 3 right;left;unfold twoNear;split;[exact I0|split;[fold k in Lt;clear - Lt E2;lia|exact Un]]|].
     apply two_lawV;[clear - K9;fold k;lia|clear - I0;lia|exact E2| |exact Gn]. intro R. apply NG. left. exact R.
   + apply lin3yb7_w_xz0_flag.lawV;[exact K9|exact I5| |exact Gn|exact Lt]. intros [(Ms & [G|[G|(G1 & G2 & [G3|(G3 & G4)])]])|[(_ & _ & G)|G]].
     * fold k in G. lia.
     * apply NG. left. exact (conj Ms (or_introl G)).
     * apply NG. left. exact (conj Ms (or_intror (conj G1 (conj G2 G3)))).
     * apply NG. right. left. exact (conj G3 (conj Ms (conj G1 (conj G2 G4)))).
     * fold k in G. lia.
     * apply NG. do 4 right. exact G.
 - apply lin3yb7_w_xz0_flag.lawV;[exact K9|exact I5| |exact Gn|exact Lt]. fold k. intros [((_ & _ & G) & _)|[(_ & G & _)|((_ & G & _) & _)]];lia.
Qed.
Theorem flagY k m i : carryV k m i=true -> row_carry k m i. Proof. exact (lin3yb7_w_xz0_flag.flagV k m i). Qed.
Theorem tiedY k m i : carryV k m i=true -> lU k m (S i)=lM k m (S i) -> rowGapY k m i.
Proof. intros C E. do 4 right. exact (conj (flagY k m i C) E). Qed.
Theorem goneY k m i : carryV k m i=true -> goneAt k m (S i) -> rowGapY k m (S i).
Proof.
 intros C G. right. left. split;[|exact G]. exists i. split;[reflexivity|]. apply lin3yb7_w_xz0_deep.carryV_L in C. unfold lin3yb7_w_xy2_kind.carryL in C. apply andb_prop in C as [C _]. exact C.
Qed.
(* ON THE LINE'S OWN DATES *)
Theorem gapY_line k i : 9<=k -> i+5<=k -> rowGapY k (lin3yb1_own.rootM k) i -> lin3yb7_w_xy9_edge.restAt k (lin3yb1_own.rootM k) i \/ belowGone k (lin3yb1_own.rootM k) i \/ lin3xy9_far.nearAt k (lin3yb1_own.rootM k) i \/ lin3yb7_w_yb1_ckind.carry_tied k (lin3yb1_own.rootM k) i.
Proof.
 intros K I [G|[G|[(G & Un)|[(G0 & G & Un)|G]]]];[left;exact G|right;left;exact G| | |do 3 right;exact G];do 2 right;left.
 - destruct (lin3xy9_far.near_rows k i K I G Un) as (A & B). exact (conj A (conj B (conj (conj G Un) (lin3xy9_far.near_bound k i K I G Un)))).
 - subst i. pose proof (lin3xy9_far.two_far k K). lia.
Qed.
