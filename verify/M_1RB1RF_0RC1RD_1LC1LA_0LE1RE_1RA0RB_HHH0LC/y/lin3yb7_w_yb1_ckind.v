(* lin3yb7_w_yb1_ckind (stage lin3yb1, by hand): THE KIND OF EVERY ROW OF THE LINE FROM ITS DATE, CARRIES INCLUDED, no numeric test.
   k = level n, m = the root's last call, U = lU k m, D = lM k m, table index i: 0 = row two, S j = row j+3.
   rowGapC k m i : what is left of lin3yb1_kind.rowGap: miss, edge, high2, mid2 as they were, and of row_carry only
     carry_top  (contact over 11/2, or from row four on 5 or more), carry_mid (from row four on, contact in the window 28/15 .. 2 of lin3e774_residue.middle),
     carry_tied (the row above has no paid date before its deadline), carry_tall (the row above is paid, its marker 0 at its deadline is over AP and it has fewer than two markers to spare).
   gapC_in : rowGapC -> rowGap.
   any_kind : one untied row on any deck;  next_mark : marker 0 of the row above at its deadline is saved or gone;
   rows_orC : off the gaps lin3ya7_rest.rowsGiven;  bumped_orC : with the low root of remainder 3 lin3yb1_rows2.rowsBumpedG.  No level, no step bound. *)
From L3 Require lin3yb7_w_yb1_one lin3yb1_kind2 lin3yb1_crows lin3yb1_carry lin3yb7_w_yb1_bare lin3xt3_lcut lin3xt3_lrows lin3xt3_lorbit lin3exv_edge lin3xs6_z_xk4_kind lin3e786_good lin3e774_third lin3h32_line lin3h36_four lin3h30_ladder.

From L3 Require lin3yb1_kind lin3yb1_four lin3yb1_again lin3yb1_rows2 lin3yb1_own lin3yb1_root.
From L3 Require lin3e227_relay lin3e27_geo lin3e38_lvl lin3e40_w4 lin3e227_upper lin3e9_unit lin3e318_three lin3e39_inst lin3e41_fin lin3e41_tow lin3e565_seed lin3e565_tail lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e579_speed lin3e695_drop lin3e774_land lin3e774_residue lin3e774_third lin3e786_good lin3e772_index lin3ex6_open lin3ex6u_c_i40_toll lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3h05_origin lin3h17_e546_gate lin3h22_values lin3h32_rows lin3h36_four lin3h68_price lin3i27_grow lin3i31_tower lin3i37_inst lin3i37_row lin3i38_kept lin3i43_cut lin3i43_rows lin3w11_mass lin3w11_rows lin3x12_guard lin3x12_line lin3x17_row lin3x20_guard lin3xg2_orbit lin3xg2_row lin3xg2_rows lin3xk4_rows lin3xs6_z_xk4_kind lin3xs6_z_xg2_kind lin3xs6_z_f10_guard lin3xt3_lcut lin3xt3_lorbit lin3xt3_lrows lin3ya8_z_xt0_lkind lin3ya8_z_xt0_line lin3ya8_z_xt3_lfree lin3ya3_rows lin3xg2_free lin3xv6_kind lin3e304_many lin3e555_order lin3ya7_rest lin3e257_budget lin3h36_four
  lin3yb1_date lin3yb1_rect lin3yb1_zero lin3yb1_paid.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3e35_kap.
Import ListNotations.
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
Local Notation carryEnd := lin3yb1_carry.carryEnd.
Local Notation bareOf := lin3yb1_carry.bareOf.
Local Notation dueOf := lin3xt3_lcut.dueOf.
Local Notation FE := lin3f27_link.FE.
Local Notation lX := lin3yb1_date.lX.
Local Notation row_carry := lin3yb1_kind.row_carry.
(* THE GAPS OF ONE ROW *)
Definition tallAt (k m i:nat) : Prop := (tollL (lSz k i)<=lP k i (lU k m i))%Z /\ (AP (lSz k i)<lX k i (lM k m i) 0)%Z /\ (lX k i (lU k m i) (lU k m i/2-2)<=AP (lSz k i))%Z.
Definition carry_top (k m i:nat) : Prop := row_carry k m i /\ ((11*4^Z.of_nat (lSz k i)<2*lP k i (lU k m i))%Z \/ 2<=i /\ (5*4^Z.of_nat (lSz k i)<=lP k i (lU k m i))%Z).
Definition carry_mid (k m i:nat) : Prop := row_carry k m i /\ 2<=i /\ (112*4^Z.of_nat (lSz k i)<15*chargeAt (lSz k i) (lP k i (lU k m i)))%Z /\
 (chargeAt (lSz k i) (lP k i (lU k m i))<8*4^Z.of_nat (lSz k i)+3*Z.of_nat (lSz k i)+12)%Z.
Definition carry_tied (k m i:nat) : Prop := row_carry k m i /\ lU k m (S i)=lM k m (S i).
Definition carry_tall (k m i:nat) : Prop := row_carry k m i /\ tallAt k m (S i).
Definition carryGap (k m i:nat) : Prop := carry_top k m i \/ carry_mid k m i \/ carry_tied k m i \/ carry_tall k m i.
Definition rowGapC (k m i:nat) : Prop := lin3yb1_kind.row_miss k m i \/ lin3yb1_kind.row_edge k m i \/ lin3yb1_kind.row_high2 k m i \/ lin3yb1_kind.row_mid2 k m i \/ carryGap k m i.
Theorem gapC_in k m i : rowGapC k m i -> rowGap k m i.
Proof. unfold rowGapC,carryGap,carry_top,carry_mid,carry_tied,carry_tall,lin3yb1_kind.rowGap. tauto. Qed.
Lemma scale_off a b c e : (a*(16336*c)=b*(16336*e) -> a*c=b*e)%Z.
Proof. intro H. apply (Z.mul_reg_l _ _ 16336 ltac:(lia)). replace (16336*(a*c))%Z with (a*(16336*c))%Z by ring. rewrite H. ring. Qed.
(* MARKER 0 OF THE ROW ABOVE, from the contact of the carrying row *)
Theorem next_mark k i d r W d' r' W' t : 7<=k -> LvD d -> dlam d=lamT (S i) -> dkap d=kapT k (S i) -> dP d=PL k (S (S i)) -> lin3e27_geo.vL (lamT (S i)) (kapT k (S i)) r=W -> (16336*W=lin3w11_mass.massR k i)%Z ->
 LvD d' -> dlam d'=lamT (S (S i)) -> dkap d'=kapT k (S (S i)) -> dP d'=PL k (S (S (S i))) -> lin3e27_geo.vL (lamT (S (S i))) (kapT k (S (S i))) r'=W' -> (16336*W'=lin3w11_mass.massR k (S i))%Z ->
 5<=t -> (valueAt d r (4*t) (2*t)<=15*4^Z.of_nat (dP d))%Z -> (valueAt d' r' (t-3) 0<=AP (dP d'))%Z \/ spentMark d' r' (t-3).
Proof.
 intros K D El Ek Ep B Ma D' El' Ek' Ep' B' Ma' T C. set (x:=valueAt d r (4*t) (2*t)) in *. set (x':=valueAt d' r' (t-3) 0) in *.
 pose proof (lin3i43_cut.mass_at d r (4*t) (2*t) D ltac:(lia)) as V. rewrite El,Ek,B in V. fold x in V.
 pose proof (lin3i43_cut.mass_at d' r' (t-3) 0 D' ltac:(lia)) as V'. rewrite El',Ek',B' in V'. fold x' in V'.
 assert (E:(16336*lin3e27_geo.vL (lamT (S i)) (kapT k (S i)) x=lG k i (4*t) (2*t))%Z) by (rewrite V;unfold lin3yb1_date.lG;rewrite <-Ma;ring).
 assert (E':(16336*lin3e27_geo.vL (lamT (S (S i))) (kapT k (S (S i))) x'=lG k (S i) (t-3) 0)%Z) by (rewrite V';unfold lin3yb1_date.lG;rewrite <-Ma';ring).
 pose proof (lin3yb1_zero.mass_row k i t ltac:(lia)) as M0. rewrite <-E,<-E' in M0.
 assert (Lk:lin3exv_edge.linked k (S i) x x').
 { split.
   - assert (N:(0<=lG k i (4*t) (2*t))%Z) by (unfold lin3yb1_date.lG;apply Z.mul_nonneg_nonneg;[apply lin3exv_edge.gain_nn,lin3e40_w4.lamT_ge|exact (Z.lt_le_incl _ _ (lin3w11_mass.massR_pos k i ltac:(lia)))]). rewrite <-E in N. unfold lin3e27_geo.vL in N. lia.
   - unfold lin3e27_geo.vL in M0. exact (scale_off _ _ _ _ M0). }
 rewrite Ep in C. pose proof (lin3exv_edge.next_cap k (S i) _ _ K Lk 15 ltac:(lia) C) as Up.
 assert (X0:(0<4^Z.of_nat (PL k (S (S (S i)))))%Z) by (apply Z.pow_pos_nonneg;lia).
 assert (V64:(valueAt d' r' (t-3) 0<=64*4^Z.of_nat (dP d'))%Z) by (fold x';rewrite Ep';lia).
 destruct (lin3yb1_four.before_dk k (S i) d' r' W' (t-3) K D' El' Ek' Ep' B' ltac:(lia) V64) as (A & A'). rewrite <-Ep' in X0.
 destruct (Z.le_gt_cases x' (AP (dP d'))) as [S0|G];[left;exact S0|right]. unfold lin3exv_edge.spentMark. fold x'. fold x' in V64. lia.
Qed.
(* THE CHOICE BY THE NUMBERS *)
Definition paidN (k m i:nat) : bool := Z.leb (tollL (lSz k i)) (lP k i (lU k m i)).
Definition tieN (k m i:nat) : bool := Nat.eqb (lU k m i) (lM k m i).
Definition carryN (k m i:nat) : bool := negb (tieN k m i) && negb (paidN k m i) && Nat.eqb (sl (lU k m i)) 3.
Definition dateN (k m i:nat) : nat := if tieN k m i || paidN k m i then lU k m i else S (lU k m i).
Definition wordN (k m i:nat) (d:ldat) (r:Z) : lin3e257_budget.fields := let u:=lU k m i in
 if tieN k m i || paidN k m i then cutFields d r (thirdLength u) (sl u) else if Nat.eqb (sl u) 3 then bareOf d r u (thirdLength u) else dueOf d r u.
Definition frontN (k m i:nat) : lin3f27_link.front->lin3f27_link.front := let u:=lU k m i in
 if tieN k m i then lin3x20_guard.tieFront3 (sl u) else if paidN k m i then (fun _=>lin3x12_guard.cutFront (sl u)) else if Nat.eqb (sl u) 3 then (fun _=>FE) else (fun _=>lin3xt3_lcut.dueFront (sl u)).
Section Any.
Variables (n m i:nat) (d:ldat) (W:Z) (xs:nat->Z) (pm:nat).
Local Notation ka := (level n).
Local Notation r := (xs 0).
Local Notation u := (lU (level n) m i).
Local Notation D := (lM (level n) m i).
Local Notation h := (thirdLength (lU (level n) m i)).
Local Notation q := (sl (lU (level n) m i)).
Hypothesis K : 9<=ka<=ka.
Hypothesis I : S i<=ka.
Hypothesis El : dlam d=lamT (S i).
Hypothesis Ek : dkap d=kapT ka (S i).
Hypothesis Ep : dP d=PL ka (S (S i)).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) (5+2*h).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Dh : dh d<=4*ka+20.
Hypothesis Mny : (4*dM d<=4^Z.of_nat (dP d))%Z.
Hypothesis Bw : lin3e27_geo.vL (lamT (S i)) (kapT ka (S i)) r=W.
Hypothesis Ma : (16336*W=lin3w11_mass.massR ka i)%Z.
Hypothesis U9 : 9<=u.
Hypothesis Big : 8*ka+400<=h.
Hypothesis Zero : (valueAt d r (D-1) 0<=AP (dP d))%Z.
Hypothesis Upm : u<pm.
Hypothesis Pm : pm<=D<=S pm.
Hypothesis NG : ~rowGapC ka m i.
Hypothesis Gd : i<=1 -> lin3e774_residue.middle (dP d) (rowPrice d r u) -> lin3e774_land.good (dP d) (dh d) (lin3e774_residue.startT (dP d) (rowPrice d r u)).
Hypothesis Rd : i<=1 -> forall h b c x,lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (10+4*h) (5+2*h)) b -> lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (S (10+4*h)) (5+2*h)) c ->
   (0<=lin3e229_hit.hitY (dP d) b c x)%Z -> (8*lin3e229_hit.hitY (dP d) b c x+8<=23*4^Z.of_nat (2*S (dP d)+2))%Z -> lin3e582_route.childReady (2*S (dP d)+2) (lin3e229_hit.hitY (dP d) b c x).
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Lemma val w a : a<=w -> valueAt d r w a=lX ka i w a. Proof. exact (lin3yb1_rect.value_is ka i d r w a W (proj1 R) El Ek Bw Ma). Qed.
Lemma Mp : (0<W)%Z. Proof. pose proof (lin3w11_mass.massR_pos ka i ltac:(clear - K;lia)). lia. Qed.
Lemma price_n : rowPrice d r u=lP ka i u. Proof. change (valueAt d r u (u/2)=lP ka i u). apply val. apply Nat.Div0.div_le_upper_bound. lia. Qed.
Theorem any_kind : tieN ka m i=false ->
 (if carryN ka m i then carryEnd d r h (dateN ka m i) pm (wordN ka m i d r) else rowEnd d r h (dateN ka m i) pm (wordN ka m i d r)) /\ keepRow d r (dateN ka m i) pm /\
 linkC false d r (dateN ka m i) D D (wordN ka m i d r) (frontN ka m i) /\
 (((valueAt d r D 0<=AP (dP d))%Z \/ spentMark d r D) -> ~tallAt ka m i -> linkC true d r (dateN ka m i) D (S D) (wordN ka m i d r) (frontN ka m i)) /\
 u<=dateN ka m i<D /\ (carryN ka m i=true -> forall fr,frontN ka m i fr<>lin3f27_link.FV).
Proof.
 intro Nt. destruct (lin3yb1_date.split_date u U9) as (Eu & Q). pose proof price_n as Pr. pose proof Mp as Mp0.
 assert (Ltd:u<D) by (unfold tieN in Nt;apply Nat.eqb_neq in Nt;pose proof (lin3yb1_date.date_dead ka m i);lia).
 assert (V8:(4^Z.of_nat (dP d)<=8*rowPrice d r u)%Z).
 { rewrite Pr,Ep. destruct (proj1 (proj2 (lin3yb1_date.date_line ka m i))) as [E|E];[lia|]. exact (lin3yb1_kind.eighth _ (lin3yb1_date.lCeil ka i) _ (lin3w11_rows.size_ge ka i K7) eq_refl E). }
 assert (Eu':thirdDate h+q=u) by (symmetry;exact Eu).
 pose proof (lin3yb7_w_yb1_one.paid_kind n i d W xs h q D pm K I El Ek Ep R Ra Li Co Dh Q Big Zero ltac:(rewrite Eu';exact Upm) Pm) as Kp.
 pose proof (lin3yb7_w_yb1_one.due_kind n i d W xs h q D pm K I El Ek Ep R Ra Li Co Dh Mny Bw Mp0 Big Zero) as Kd.
 pose proof (lin3yb7_w_yb1_one.carry_kind n i d W xs h q D pm K I El Ek Ep R Ra Li Co Dh Mny Bw Mp0 Q Big Zero) as Kc.
 rewrite Eu' in Kp,Kd,Kc. unfold carryN,dateN,wordN,frontN. cbv zeta. rewrite Nt. cbn [orb negb andb].
 assert (Sz:PL ka (S (S i))=lSz ka i) by reflexivity.
 destruct (paidN ka m i) eqn:Pb;cbn [orb negb andb].
 - unfold paidN in Pb. apply Z.leb_le in Pb. destruct (Kp ltac:(rewrite Pr,Ep;exact Pb)) as (A & B & C & E).
   split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[|split;[lia|discriminate]].
   intros Sv Nt2. apply E. destruct Sv as [Sv|Sp];[left;exact Sv|]. right. split;[exact Sp|].
   destruct (Z_lt_ge_dec (AP (lSz ka i)) (lX ka i u (u/2-2))) as [H|H].
   + rewrite Ep,val by (pose proof (Nat.Div0.div_le_upper_bound u 2 u ltac:(lia));lia). exact H.
   + exfalso. apply Nt2. split;[exact Pb|]. split;[|lia]. destruct Sp as (Ov & _). rewrite Ep,val in Ov by lia. exact Ov.
 - unfold paidN in Pb. apply Z.leb_gt in Pb.
   assert (Cap:(lP ka i u<=AP (lSz ka i))%Z).
   { destruct (Z_lt_ge_dec (AP (lSz ka i)) (lP ka i u)) as [A|A];[exfalso;apply NG;left;split;[exact Ltd|lia]|lia]. }
   assert (Eg:u+2<D).
   { destruct (le_lt_dec D (u+2)) as [E|E];[exfalso;apply NG;right;left;split;[exact Ltd|split;[exact Cap|exact E]]|exact E]. }
   destruct (Nat.eqb_spec q 3) as [Q3|Q3].
   + (* carry *)
     assert (Rc:row_carry ka m i) by exact (conj Ltd (conj Cap Q3)).
     assert (Nc:~carryGap ka m i) by (intro G;apply NG;do 4 right;exact G).
     assert (C11:(2*lP ka i u<=11*4^Z.of_nat (lSz ka i))%Z).
     { destruct (Z_le_dec (2*lP ka i u) (11*4^Z.of_nat (lSz ka i))) as [H|H];[exact H|exfalso;apply Nc;left;split;[exact Rc|left;exact (proj1 (Z.nle_gt _ _) H)]]. }
     specialize (Kc Upm Pm V8 Eg ltac:(rewrite Pr,Ep;exact Pb) Q3 ltac:(rewrite Pr,Ep;exact Cap) ltac:(rewrite Pr,Ep;exact C11)).
     destruct Kc as (A & B & C & E).
     * intro Mi. destruct (le_lt_dec i 1) as [I1|I1];[exact (Gd I1 Mi)|exfalso]. apply Nc. right;left. split;[exact Rc|]. split;[lia|]. destruct Mi as (M1 & M2). unfold lin3e774_residue.scale in M1,M2. rewrite Pr,Ep in M1,M2. exact (conj M1 M2).
     * destruct (le_lt_dec i 1) as [I1|I1];[right;intros b c;exact (Rd I1 h b c _)|left].
       rewrite Pr,Ep. destruct (Z_lt_ge_dec (lP ka i u) (5*4^Z.of_nat (lSz ka i))) as [H|H];[exact H|exfalso]. apply Nc. left. split;[exact Rc|right;split;[lia|lia]].
     * split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[intros Sv _;exact (E Sv)|]. split;[lia|]. intros _ fr. discriminate.
   + (* due *)
     assert (Du:lin3xt3_lrows.dueKind i d r u q).
     { unfold lin3xt3_lrows.dueKind. rewrite Pr,Ep. change (PL ka (S (S i))) with (lSz ka i).
       destruct (Nat.eq_dec q 1) as [Q1|Q1];[left|right;split;[lia|exact Cap]].
       split;[exact Q1|]. split;[|split;[exact Cap|split;[exact Pb|]]].
       - destruct (Z_lt_ge_dec (352*4^Z.of_nat (lSz ka i)) (15*chargeAt (lSz ka i) (lP ka i u))) as [H|H];[exfalso|lia]. apply NG. do 2 right;left. exact (conj Ltd (conj Cap (conj Q1 H))).
       - destruct (le_lt_dec i 1) as [I1|I1];[left;exact I1|right]. destruct (Z_lt_ge_dec (112*4^Z.of_nat (lSz ka i)) (15*chargeAt (lSz ka i) (lP ka i u))) as [H|H];[exfalso|lia]. apply NG. do 3 right;left. exact (conj Ltd (conj Cap (conj Q1 (conj I1 H)))). }
     destruct (Kd Pm V8 Eg Du) as (A & B & C & E).
     { intros Q1 Mi. destruct Du as [(_ & _ & _ & _ & [X|X])|([X|X] & _)];[exact (Gd X Mi)|exfalso;exact (lin3xt3_lorbit.no_middle _ _ X Mi)|lia|lia]. }
     split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[intros Sv _;exact (E Sv)|]. split;[lia|discriminate].
Qed.
End Any.
Lemma two_names k : dlam (lin3e41_fin.d3K k 80 80 0)=lin3e39_inst.lam3 /\ dkap (lin3e41_fin.d3K k 80 80 0)=lin3e39_inst.kap3K k /\ dP (lin3e41_fin.d3K k 80 80 0)=lin3e514_deficit.upstairs k.
Proof.
 destruct (lin3i43_rows.coord2 k 80 80 0) as (A & B & C). rewrite A,B,C. split;[exact (eq_sym lin3e41_fin.lam3_T)|]. split;[exact (eq_sym (lin3e41_fin.kap3K_T k))|].
 unfold lin3e514_deficit.upstairs. reflexivity.
Qed.
Lemma last_split (g:nat->lin3f27_link.front->lin3f27_link.front) a : forall b i f,lin3xg2_free.lastG g i (a+b) f=lin3xg2_free.lastG g (i+a) b (lin3xg2_free.lastG g i a f).
Proof. induction a as [|a IH];intros b i f;[rewrite Nat.add_0_r;reflexivity|]. cbn [Nat.add lin3xg2_free.lastG]. rewrite IH. f_equal. lia. Qed.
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
Hypothesis NCo : forall i,i+5<=ka -> ~lin3yb1_kind.row_corner ka m i.
Hypothesis CM : c<M.
Hypothesis Sz : rowSizes ka h2x q2 c Hf qf.
Hypothesis Ti : rowTies M c Hf qf.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Let K9 : 9<=ka. Proof. clear - K. lia. Qed.
Hypothesis NG : forall i,i+5<=ka -> ~rowGapC ka m i.
Let Two := lin3yb1_kind.Two n m c K Lim Tp NT NCo CM.
Let Rect := lin3yb1_kind.Rect n m c K Lf Lim Tp NT NCo CM.
Let two_dt := lin3yb1_kind.two_dt n m K Tp.
Let row_dt := lin3yb1_kind.row_dt n m K Tp.
Let row_mj := lin3yb1_kind.row_mj n m.
Let low := lin3yb1_kind.low n m K Tp.
Let base2 := lin3yb1_kind.base2 n m K Lim.
Let Ch := lin3yb1_kind.Ch n m c K Tp NT CM.
Definition ccN (j:nat) : bool := Nat.ltb j M && carryN ka m (S j).
Local Notation uu := (fun j=>dateN ka m (S j)).
Local Notation vv := (fun j=>wordN ka m (S j) (ds j) (bT j)).
Local Notation ff := (fun j=>frontN ka m (S j)).
Local Notation CT := (carryN ka m 0).
Local Notation u2 := (dateN ka m 0).
Local Notation v2 := (wordN ka m 0 d2 amK).
Local Notation f2 := (frontN ka m 0).
Lemma carry_facts i : carryN ka m i=true -> i+5<=ka -> row_carry ka m i.
Proof.
 intros C I. unfold carryN,tieN,paidN in C. apply andb_prop in C as [C Q3]. apply andb_prop in C as [T Pb]. apply Nat.eqb_eq in Q3. apply negb_true_iff in T,Pb. apply Nat.eqb_neq in T. apply Z.leb_gt in Pb.
 assert (Ltd:U i<D i) by (pose proof (lin3yb1_date.date_dead ka m i);lia). split;[exact Ltd|]. split;[|exact Q3].
 destruct (Z_lt_ge_dec (AP (lSz ka i)) (lP ka i (U i))) as [A|A];[exfalso;apply (NG i I);left;split;[exact Ltd|lia]|lia].
Qed.
Lemma carry_low i : carryN ka m i=true -> i+5<=ka -> S i+5<=ka /\ U (S i)<D (S i) /\ ~tallAt ka m (S i) /\ (2*lP ka i (U i)<=11*4^Z.of_nat (lSz ka i))%Z.
Proof.
 intros C I. pose proof (carry_facts i C I) as Rc. assert (Nc:~carryGap ka m i) by (intro G;apply (NG i I);do 4 right;exact G).
 assert (H6:S i+5<=ka).
 { destruct (Nat.eq_dec i (ka-5)) as [E|N];[exfalso|lia]. pose proof Tp as Tp1. destruct Tp1 as (_ & _ & _ & _ & E5 & M5). destruct Rc as (L & _). rewrite E in L. lia. }
 split;[exact H6|]. split.
 - destruct (Nat.eq_dec (U (S i)) (D (S i))) as [E|E];[exfalso;apply Nc;do 2 right;left;exact (conj Rc E)|]. pose proof (lin3yb1_date.date_dead ka m (S i)). lia.
 - split;[intro G;apply Nc;do 3 right;exact (conj Rc G)|]. destruct (Z_le_dec (2*lP ka i (U i)) (11*4^Z.of_nat (lSz ka i))) as [H|H];[exact H|exfalso;apply Nc;left;split;[exact Rc|left;exact (proj1 (Z.nle_gt _ _) H)]].
Qed.
Lemma cc_is j : j<=M -> ccN j=carryN ka m (S j).
Proof.
 intro J. unfold ccN. destruct (Nat.ltb_spec j M) as [L|L];[reflexivity|]. cbn [andb]. destruct (carryN ka m (S j)) eqn:C;[exfalso|reflexivity].
 destruct (carry_low (S j) C ltac:(lia)) as (H & _). lia.
Qed.
Lemma under_is j : j<=M -> lin3yb1_crows.under CT ccN j=carryN ka m j. Proof. intro J. destruct j as [|j];[reflexivity|]. exact (cc_is j ltac:(lia)). Qed.
Lemma carry_over j : c<=j -> ccN j=false.
Proof.
 intro J. unfold ccN. destruct (Nat.ltb_spec j M) as [L|L];[|reflexivity]. cbn [andb]. destruct (carryN ka m (S j)) eqn:C;[exfalso|reflexivity].
 destruct (carry_low (S j) C ltac:(lia)) as (I6 & Lt & _). pose proof (proj1 Ti j ltac:(lia)) as T1. pose proof (row_dt (S j) ltac:(lia)) as Edt. pose proof (row_mj (S j)) as Emj. cbn [lin3ex6u_y01h_rows.Mf] in Emj. lia.
Qed.
(* marker 0 of row j+3 at its deadline when the row below carries *)
Lemma mark_gen j d r W : j<=M -> carryN ka m j=true -> LvD d -> dlam d=lamT (S j) -> dkap d=kapT ka (S j) -> dP d=PL ka (S (S j)) -> lin3e27_geo.vL (lamT (S j)) (kapT ka (S j)) r=W -> (16336*W=lin3w11_mass.massR ka j)%Z ->
 (valueAt (ds j) (bT j) (Mj j) 0<=AP (dP (ds j)))%Z \/ spentMark (ds j) (bT j) (Mj j).
Proof.
 intros J C Dv El Ek Ep B Ma. pose proof (carry_facts j C ltac:(lia)) as (_ & _ & Q3). destruct (carry_low j C ltac:(lia)) as (_ & _ & _ & C11). pose proof (low j ltac:(lia)) as L49.
 destruct (lin3yb1_date.split_date (U j) ltac:(lia)) as (Eu & _). rewrite Q3 in Eu.
 destruct (lin3xg2_rows.coords n j) as (El' & Ek' & Ep'). rewrite row_mj. change (D (S j)) with (thirdLength (U j)). rewrite (lin3i27_grow.baseT_low n d2 ds j).
 assert (E4:U j=4*(thirdLength (U j)+3)) by (unfold thirdDate in Eu;lia). set (t:=thirdLength (U j)+3) in *. replace (thirdLength (U j)) with (t-3) by (unfold t;lia).
 refine (next_mark ka j d r W (ds j) (xs j 0) _ t K7 Dv El Ek Ep B Ma (proj1 (Rect j J)) El' Ek' Ep' (lin3yb1_kind.base_row n m c K Lf Lim Tp NT NCo CM j J) (lin3xg2_rows.row_mass n K j) ltac:(lia) _).
 rewrite (lin3yb1_rect.value_is ka j d r (4*t) (2*t) W Dv El Ek B Ma ltac:(lia)),Ep. unfold lin3yb1_date.lP in C11. rewrite E4 in C11. replace (4*t/2) with (2*t) in C11 by (apply (Nat.div_unique (4*t) 2 (2*t) 0);lia).
 change (PL ka (S (S j))) with (lSz ka j). pose proof (Z.pow_nonneg 4 (Z.of_nat (lSz ka j)) ltac:(lia)). lia.
Qed.
Lemma mark_row j : j<=M -> carryN ka m j=true -> (valueAt (ds j) (bT j) (Mj j) 0<=AP (dP (ds j)))%Z \/ spentMark (ds j) (bT j) (Mj j).
Proof.
 intros J C. destruct j as [|i].
 - destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep). exact (mark_gen 0 d2 amK _ J C (proj1 Two) El Ek Ep base2 (lin3x12_line.line_two ka K7)).
 - destruct (lin3xg2_rows.coords n i) as (El & Ek & Ep).
   exact (mark_gen (S i) (ds i) (xs i 0) _ J C (proj1 (Rect i ltac:(lia))) El Ek Ep (lin3yb1_kind.base_row n m c K Lf Lim Tp NT NCo CM i ltac:(lia)) (lin3xg2_rows.row_mass n K i)).
Qed.
Theorem kind_rowC j : j<=M -> lin3yb1_crows.rowKind n h2x c Hf qf uu vv CT ccN j (ff j).
Proof.
 intro J. pose proof (row_dt j J) as Edt. pose proof (row_mj j) as Emj. pose proof (low (S j) ltac:(lia)) as L49. pose proof (lin3yb1_kind.EM n K) as EM.
 destruct (lin3xg2_rows.coords n j) as (El & Ek & Ep). destruct (lin3xg2_orbit.facts_row n M K EM j J) as (_ & Ra & Li & Co & Dh).
 pose proof (Rect j J) as R. pose proof (lin3i27_grow.baseT_low n d2 ds j) as E0.
 unfold lin3yb1_crows.rowKind,lin3yb1_crows.DD. rewrite (under_is j J),(cc_is j J). destruct (tieN ka m (S j)) eqn:Tb.
 - pose proof Tb as Tb'. unfold tieN in Tb'. apply Nat.eqb_eq in Tb'. assert (Eq:dt Hf qf j=Mj j) by (rewrite Edt,Emj;exact Tb').
   assert (Cj:carryN ka m j=false) by (destruct (carryN ka m j) eqn:C;[exfalso;destruct (carry_low j C ltac:(lia)) as (_ & L & _);lia|reflexivity]). rewrite Cj.
   assert (Cs:carryN ka m (S j)=false) by (unfold carryN;rewrite Tb;reflexivity). rewrite Cs. unfold dateN,wordN,frontN. cbv zeta. rewrite Tb. cbn [orb]. change (thirdLength (U (S j))) with (Hf j). change (sl (U (S j))) with (qf j). rewrite <-Edt.
   pose proof (lin3xs6_z_xk4_kind.kind_tie n M h2x q2 c Hf qf K Sz Rect j J Eq) as (A & B).
   split;[exact A|]. split;[intros mg fr Mg _ _;destruct (B mg fr (conj Mg (Z.le_refl _))) as [G|G];[left|right;left];exact G|]. split;[lia|]. split;[intros _;split;reflexivity|]. split;discriminate.
 - assert (Lt:U (S j)<D (S j)) by (unfold tieN in Tb;apply Nat.eqb_neq in Tb;pose proof (lin3yb1_date.date_dead ka m (S j));lia).
   assert (Jc:j<=c).
   { destruct (le_lt_dec j c) as [H|H];[exact H|exfalso]. destruct j as [|j'];[lia|]. pose proof (proj1 Ti j' ltac:(lia)) as T1. cbn [lin3ex6u_y01h_rows.Mf] in Emj. lia. }
   assert (Big:8*ka+400<=Hf j) by exact (proj2 (proj2 (proj2 Sz)) j Jc).
   assert (Gd:S j<=1 -> lin3e774_residue.middle (dP (ds j)) (rowPrice (ds j) (xs j 0) (U (S j))) -> lin3e774_land.good (dP (ds j)) (dh (ds j)) (lin3e774_residue.startT (dP (ds j)) (rowPrice (ds j) (xs j 0) (U (S j))))).
   { intros J0 Mi. assert (j=0) by lia. subst j. rewrite <-Edt in Mi|-*. set (x:=dt Hf qf 0) in *. revert Mi.
     apply (lin3e774_third.third_good ka (rowPrice (ds 0) (xs 0 0) x) ltac:(clear - K;lia)).
     pose proof (lin3i37_row.marked_age (ds 0) (xs 0 0) x 2 (proj1 R) Co El (age_all ka _ 2 _ _ Dh Big)) as Mk.
     specialize (Mk x (x/2) (le_n _) (le_n _)). assert (E1:dh (ds 0)=ka+9) by reflexivity. rewrite E1 in Mk. assert (E2:forall a:Z,a=dc (ds 0) -> a=dc (lin3h36_four.e4 ka 0)) by (intros a Ha;exact Ha). apply E2 in Mk. clear - Mk.
     assert (E3:forall d r v,rowPrice d r v=valueAt d r v (v/2)) by reflexivity. rewrite E3. revert Mk. generalize (valueAt (ds 0) (xs 0 0) x (x/2)). intros y Mk. rewrite Mk. unfold lin3h36_four.e4,lin3e41_fin.d4K,lin3e41_tow.dc. reflexivity. }
   assert (Rd:S j<=1 -> forall h b c0 x,lin3h32_line.massG (ds j) (lin3ex6u_y01h_rows.rowW ka j) (lin3h32_line.cfL (dlam (ds j)) (10+4*h) (5+2*h)) b -> lin3h32_line.massG (ds j) (lin3ex6u_y01h_rows.rowW ka j) (lin3h32_line.cfL (dlam (ds j)) (S (10+4*h)) (5+2*h)) c0 ->
     (0<=lin3e229_hit.hitY (dP (ds j)) b c0 x)%Z -> (8*lin3e229_hit.hitY (dP (ds j)) b c0 x+8<=23*4^Z.of_nat (2*S (dP (ds j))+2))%Z -> lin3e582_route.childReady (2*S (dP (ds j))+2) (lin3e229_hit.hitY (dP (ds j)) b c0 x)).
   { intros J0 h b c0 x. assert (j=0) by lia. subst j. unfold lin3ex6u_y01h_rows.rowW. rewrite <-lin3i40_rows.unit_three. exact (lin3yb7_w_yb1_one.ready_three ka h (ds 0) b c0 x K7 El Ek Ep). }
   pose proof (lin3yb1_kind.zero_row n m c K Lf Lim Tp NT NCo CM j J) as Ze.
   pose proof (mark_row j J) as Mk. rewrite Emj in *.
   destruct (any_kind n m (S j) (ds j) _ (xs j) (D (S j)) K ltac:(lia) El Ek Ep R Ra Li Co Dh (lin3xt3_lorbit.row_money n j) (lin3yb1_kind.base_row n m c K Lf Lim Tp NT NCo CM j J) (lin3xg2_rows.row_mass n K j) ltac:(lia) Big Ze Lt ltac:(lia) (NG (S j) ltac:(lia)) Gd Rd Tb)
    as (A & B & C & E & F & G).
   rewrite <-E0 in A,B,C,E. split;[intros _;destruct (carryN ka m (S j)) eqn:Cs;[exact A|exact (lin3ya3_rows.end_pass _ _ _ _ _ _ A)]|].
   split.
   { destruct (carryN ka m j) eqn:Cj;[|exact C]. exact (E (Mk eq_refl) (proj1 (proj2 (proj2 (carry_low j Cj ltac:(lia)))))). }
   split;[rewrite Edt;lia|]. split;[intro;lia|]. split;[intros _;exact B|exact G].
Qed.
(* ROW TWO *)
Theorem kind_twoC : lin3yb1_crows.twoKind n m h2x q2 u2 v2 CT f2 /\ linkC false d2 amK u2 (S m) (S m) v2 f2 /\ keepRow d2 amK u2 m /\
 (((valueAt d2 amK (S m) 0<=AP (dP d2))%Z \/ spentMark d2 amK (S m)) -> ~tallAt ka m 0 -> linkC true d2 amK u2 (S m) (S (S m)) v2 f2).
Proof.
 destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep). pose proof two_dt as Edt. pose proof (low 0 ltac:(lia)) as L49.
 assert (Ed:D 0=S m) by reflexivity.
 assert (Tb:tieN ka m 0=false) by (unfold tieN;apply Nat.eqb_neq;lia).
 assert (Big:8*ka+400<=h2x) by exact (proj1 (proj2 (proj2 Sz))).
 assert (Ze:(valueAt d2 amK (D 0-1) 0<=AP (dP d2))%Z) by (rewrite Ed;replace (S m-1) with m by lia;exact (lin3yb1_kind.zero_two n m c K Lim Tp NT NCo CM)).
 assert (Bw:lin3e27_geo.vL (lamT 1) (kapT ka 1) amK=lin3h32_rows.W2 ka).
 { pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Two))))) 0 ltac:(lia)) as M0. unfold lin3h32_line.massG in M0. rewrite El,Ek in M0. rewrite Z.pow_0_r in M0. rewrite Z.mul_1_l in M0. exact M0. }
 assert (Ma:(16336*lin3h32_rows.W2 ka=lin3w11_mass.massR ka 0)%Z) by (rewrite <-Bw,base2;exact (lin3x12_line.line_two ka K7)).
 destruct (any_kind n m 0 d2 _ (fun u:nat=>@lin3h22_values.amountAt true ka u) m K ltac:(lia) El Ek Ep Two (lin3xg2_orbit.two_rapid n K) (lin3i37_inst.lined_d3 ka 80 80 0 K7) (lin3xg2_orbit.compatible_two n K) (lin3xg2_orbit.two_size n K) (lin3xt3_lorbit.two_money n) Bw Ma ltac:(lia) Big Ze NT ltac:(lia) (NG 0 ltac:(lia))) as (A & B & C & E & F & G).
 - intros _. apply (lin3e786_good.second_good ka (rowPrice d2 amK (U 0)) ltac:(clear - K;lia)). rewrite <-Edt.
   exact (lin3i37_row.marked_age d2 amK (dt2 h2x q2) 1 (proj1 Two) (lin3xg2_orbit.compatible_two n K) eq_refl (age_all ka d2 1 h2x q2 (lin3xg2_orbit.two_size n K) Big) _ _ (le_n _) (le_n _)).
 - intros _ h b c0 x.
   destruct (two_names ka) as (Pa & Pb & Pc).
   pose proof (lin3yb7_w_yb1_one.ready_two ka h d2 b c0 x K7 Pa Pb Pc) as Rt. cbv zeta in Rt.
   exact Rt.
 - exact Tb.
 - assert (Um:u2<m) by exact (proj1 B). rewrite Ed in C,E.
   split;[|split;[exact C|split;[exact B|exact E]]].
   split;[unfold lin3yb1_crows.endB;destruct CT;exact A|]. split;[rewrite Edt;lia|exact G].
Qed.
Lemma front_topC f0 : lin3xg2_free.lastG ff 0 (S M) (f2 f0)=lin3f27_link.F1.
Proof.
 pose proof Tp as Tp1. destruct Tp1 as (E7 & M7 & E6 & M6 & E5 & M5).
 assert (A:forall j,S j=ka-7 \/ S j=ka-6 \/ S j=ka-5 -> frontN ka m (S j)=lin3x20_guard.tieFront3 (qf j)).
 { intros j H. unfold frontN,tieN. replace (Nat.eqb (U (S j)) (D (S j))) with true;[reflexivity|]. symmetry. apply Nat.eqb_eq. destruct H as [H|[H|H]];rewrite H;lia. }
 replace (S M) with ((M-2)+3) by lia. rewrite last_split. cbn [lin3xg2_free.lastG]. replace (0+(M-2)) with (M-2) by lia.
 rewrite (A (M-2) ltac:(lia)),(A (S (M-2)) ltac:(lia)),(A (S (S (M-2))) ltac:(lia)).
 assert (Q1:qf (M-2)=1) by (unfold lin3yb1_date.sf;replace (S (M-2)) with (ka-7) by lia;rewrite E7;reflexivity).
 assert (Q2:qf (S (M-2))=2) by (unfold lin3yb1_date.sf;replace (S (S (M-2))) with (ka-6) by lia;rewrite E6;reflexivity).
 assert (Q0:qf (S (S (M-2)))=0) by (unfold lin3yb1_date.sf;replace (S (S (S (M-2)))) with (ka-5) by lia;rewrite E5;reflexivity).
 rewrite Q1,Q2,Q0. generalize (lin3xg2_free.lastG ff 0 (M-2) (f2 f0)). intros [| |];reflexivity.
Qed.
Hypothesis Room : forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q.
Variables CR QE : nat.
Hypothesis Late : CR<S QE.
Hypothesis Gz : lin3xf3_ofree.growthO (Z.of_nat (P0K ka)) M (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>(Z.of_nat (Mj j)+1)%Z).
(* MAIN 1 *)
Theorem rows_offC : lin3ya7_rest.rowsGiven n m CR QE.
Proof.
 destruct kind_twoC as (T2 & L2 & _).
 exact (lin3yb1_crows.rows_givenC n M m h2x q2 c Hf qf u2 v2 uu vv CT ccN K (lin3yb1_kind.EM n K) Lf Lim Room Ch Sz Ti Rect Two f2 ff carry_over T2 kind_rowC CR QE Late Gz front_topC L2).
Qed.
(* MAIN 2: the low root of remainder 3 visits row two once more *)
Theorem bumped_offC : lin3yb1_own.rootC ka=4*m+15 -> (lin3yb1_root.rootX ka<=15*4^Z.of_nat (upperP ka))%Z -> ~tallAt ka m 0 -> lin3yb1_rows2.rowsBumpedG n m CR QE.
Proof.
 intros EC X15 Nt. destruct kind_twoC as (T2 & _ & Go & L2).
 exact (lin3yb1_crows.rows_bumpedC n M m h2x q2 c Hf qf u2 v2 uu vv CT ccN K (lin3yb1_kind.EM n K) Lf Lim Room Ch Sz Ti Rect Two f2 ff carry_over T2 kind_rowC CR QE Late Gz front_topC Go
  (L2 (lin3yb1_kind2.four_two n m c K Lim Tp NT NCo CM EC X15) Nt)).
Qed.
End Kind.
