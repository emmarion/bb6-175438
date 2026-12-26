(* lin3yb1_kind (stage lin3yb1, by hand): THE KIND OF EVERY ROW OF THE LINE FROM ITS DATE, no numeric test.
   k = level n, m = the root's last call, U = lin3yb1_date.lU k m (dates), D = lM k m (deadlines), table index i: 0 = row two, S j = row j+3.
   Off the named gaps of one row (lin3yb1_kind's row_* below) a row is tied, paid, or unpaid at an odd date or at a date 2 mod 4 under the 352 (and from row four on the 112) edge;
   kind_row / kind_two give lin3ya3_rows.rowKind / twoKind for it; front_top: the last front is F1. *)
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

(* THE GAPS OF ONE ROW, table index i, in the level's own integers *)
Definition row_miss (k m i:nat) : Prop := lU k m i<lM k m i /\ (AP (lSz k i)<lP k i (lU k m i)<tollL (lSz k i))%Z.
Definition row_edge (k m i:nat) : Prop := lU k m i<lM k m i /\ (lP k i (lU k m i)<=AP (lSz k i))%Z /\ lM k m i<=lU k m i+2.
Definition row_carry (k m i:nat) : Prop := lU k m i<lM k m i /\ (lP k i (lU k m i)<=AP (lSz k i))%Z /\ sl (lU k m i)=3.
Definition row_high2 (k m i:nat) : Prop := lU k m i<lM k m i /\ (lP k i (lU k m i)<=AP (lSz k i))%Z /\ sl (lU k m i)=1 /\
 (352*4^Z.of_nat (lSz k i)<15*chargeAt (lSz k i) (lP k i (lU k m i)))%Z.
Definition row_mid2 (k m i:nat) : Prop := lU k m i<lM k m i /\ (lP k i (lU k m i)<=AP (lSz k i))%Z /\ sl (lU k m i)=1 /\ 2<=i /\
 (112*4^Z.of_nat (lSz k i)<15*chargeAt (lSz k i) (lP k i (lU k m i)))%Z.
Definition row_corner (k m i:nat) : Prop := sl (lU k m i)<=1 /\
 (16336*threshold k (S i)<=lG k i (8+4*thirdLength (lU k m i)+sl (lU k m i)) (5+2*thirdLength (lU k m i)))%Z.
Definition rowGap (k m i:nat) : Prop := row_miss k m i \/ row_edge k m i \/ row_carry k m i \/ row_high2 k m i \/ row_mid2 k m i.

(* a row of mass W whose price passed its ceiling has passed an eighth of its top *)
Lemma eighth P c p : (976<=P)%nat -> c=((4^Z.of_nat P-(12*Z.of_nat P+16))/4)%Z -> (c<p)%Z -> (4^Z.of_nat P<=8*p)%Z.
Proof.
 intros H E L. pose proof (lin3xv6_kind.tops P H) as T. subst c. pose proof (Z.mul_div_le (4^Z.of_nat P-(12*Z.of_nat P+16)) 4 ltac:(lia)).
 pose proof (Z.mod_pos_bound (4^Z.of_nat P-(12*Z.of_nat P+16)) 4 ltac:(lia)). pose proof (Z.div_mod (4^Z.of_nat P-(12*Z.of_nat P+16)) 4 ltac:(lia)). lia.
Qed.
(* marker 0 of the next row, from any two decks with the line's masses *)
Theorem zero_dk k i d r W d' r' W' t : 7<=k -> LvD d -> dlam d=lamT (S i) -> dkap d=kapT k (S i) -> lin3e27_geo.vL (lamT (S i)) (kapT k (S i)) r=W -> (16336*W=lin3w11_mass.massR k i)%Z ->
 LvD d' -> dlam d'=lamT (S (S i)) -> dkap d'=kapT k (S (S i)) -> lin3e27_geo.vL (lamT (S (S i))) (kapT k (S (S i))) r'=W' -> (16336*W'=lin3w11_mass.massR k (S i))%Z ->
 3<=t -> lin3yb1_date.lOk k i (4*t)=true -> (valueAt d' r' (t-3) 0<=AP (PL k (S (S (S i)))))%Z.
Proof.
 intros K D El Ek B Ma D' El' Ek' B' Ma' T Ok. set (x:=valueAt d r (4*t) (2*t)). set (x':=valueAt d' r' (t-3) 0).
 pose proof (lin3i43_cut.mass_at d r (4*t) (2*t) D ltac:(lia)) as V. rewrite El,Ek,B in V. fold x in V.
 pose proof (lin3i43_cut.mass_at d' r' (t-3) 0 D' ltac:(lia)) as V'. rewrite El',Ek',B' in V'. fold x' in V'.
 apply (lin3yb1_zero.cap_row k i t x x' K T).
 - rewrite V. unfold lin3yb1_date.lG. rewrite <-Ma. ring.
 - rewrite V'. unfold lin3yb1_date.lG. rewrite <-Ma'. ring.
 - apply lin3yb1_date.ok_mass in Ok. replace ((4*t)/2) with (2*t) in Ok by (apply (Nat.div_unique (4*t) 2 (2*t) 0);lia).
   unfold lin3yb1_date.lG in Ok. rewrite <-Ma in Ok. assert (C:(lin3e27_geo.vL (lamT (S i)) (kapT k (S i)) x<threshold k (S i))%Z) by (rewrite V;lia).
   unfold threshold in C. cbv zeta in C. unfold lin3e27_geo.vL in C. pose proof (lin3w11_mass.lam_big (S i)) as L. change (2^20)%Z with 1048576%Z in L.
   assert (X:(x<=(4^Z.of_nat (PL k (S (S i)))-(12*Z.of_nat (PL k (S (S i)))+16))/4)%Z).
   { revert C L. generalize (lamT (S i)) (kapT k (S i)) ((4^Z.of_nat (PL k (S (S i)))-(12*Z.of_nat (PL k (S (S i)))+16))/4)%Z. clear. intros l kp c C L. nia. }
   pose proof (Z.mul_div_le (4^Z.of_nat (PL k (S (S i)))-(12*Z.of_nat (PL k (S (S i)))+16)) 4 ltac:(lia)). lia.
Qed.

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
Hypothesis NCo : forall i,i+5<=ka -> ~row_corner ka m i.
Hypothesis CM : c<M.
Hypothesis Sz : rowSizes ka h2x q2 c Hf qf.
Hypothesis Ti : rowTies M c Hf qf.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Let K9 : 9<=ka. Proof. clear - K. lia. Qed.
Lemma EM : ka=M+6. Proof. clear - K. lia. Qed.
Lemma low i : i+5<=ka -> 49<=U i. Proof. exact (lin3yb1_date.low49 ka m K9 Tp i). Qed.
Lemma date_of i : i+5<=ka -> U i=thirdDate (thirdLength (U i))+sl (U i) /\ sl (U i)<=3.
Proof. intro I. apply lin3yb1_date.split_date. pose proof (low i I). lia. Qed.
Lemma two_dt : dt2 h2x q2=U 0. Proof. exact (lin3yb1_date.two_date ka m K9 Tp). Qed.
Lemma row_dt j : j<=M -> dt Hf qf j=U (S j). Proof. exact (lin3yb1_date.row_date ka m K9 Tp j). Qed.
Lemma row_mj j : Mj j=D (S j). Proof. exact (lin3yb1_date.row_dead ka m j). Qed.
Lemma Ch : lin3xg2_rows.rowChainG M m h2x q2 c Hf qf.
Proof.
 split;[rewrite two_dt;exact NT|]. split;[|exact CM]. intros j J. rewrite (row_dt j J),row_mj. exact (lin3yb1_date.date_dead ka m (S j)).
Qed.
Lemma corner_ok i : i+5<=ka -> (lG ka i (8+4*thirdLength (U i)+sl (U i)) (5+2*thirdLength (U i))<16336*threshold ka (S i))%Z.
Proof.
 intro I. destruct (date_of i I) as (E & Q). destruct (le_lt_dec (sl (U i)) 1) as [L|L].
 - destruct (Z_lt_ge_dec (lG ka i (8+4*thirdLength (U i)+sl (U i)) (5+2*thirdLength (U i))) (16336*threshold ka (S i))) as [H|H];[exact H|].
   exfalso. apply (NCo i I). split;[exact L|lia].
 - pose proof (proj2 (proj2 (lin3yb1_date.date_line ka m i)) (8+4*thirdLength (U i)+sl (U i))) as O.
   assert (O1:lin3yb1_date.lOk ka i (8+4*thirdLength (U i)+sl (U i))=true) by (apply O;unfold thirdDate in E;lia).
   apply lin3yb1_date.ok_mass in O1. replace ((8+4*thirdLength (U i)+sl (U i))/2) with (5+2*thirdLength (U i)) in O1;[exact O1|].
   apply (Nat.div_unique _ 2 _ (sl (U i)-2));lia.
Qed.
Lemma Px2 : (lG ka 0 (lin3ex6u_y01h_rows.U2 h2x q2) (lin3ex6u_y01h_rows.K2 h2x)<16336*threshold ka 1)%Z.
Proof. exact (corner_ok 0 ltac:(lia)). Qed.
Lemma Px j : j<=M -> (lG ka (S j) (lin3ex6u_y01h_rows.Uf Hf qf j) (lin3ex6u_y01h_rows.Kf Hf j)<16336*threshold ka (S (S j)))%Z.
Proof. intro J. exact (corner_ok (S j) ltac:(lia)). Qed.
Definition Rect := lin3yb1_rect.rects_tight n M m h2x q2 c Hf qf K EM Lf Lim Ch Px2 Px.
Definition Two := lin3yb1_rect.rect_twod n M m h2x q2 c Hf qf K EM Lim Ch Px2.
Lemma base_row j : j<=M -> lin3e27_geo.vL (lamT (S (S j))) (kapT ka (S (S j))) (xs j 0)=lin3ex6u_y01h_rows.rowW ka j.
Proof.
 intro J. pose proof (lin3ex6u_c_i40_toll.base_mass _ _ _ _ _ (Rect j J)) as B. destruct (lin3xg2_rows.coords n j) as (El & Ek & _). rewrite El,Ek in B. exact B.
Qed.
Lemma val_row j u a : j<=M -> a<=u -> valueAt (ds j) (xs j 0) u a=lin3yb1_date.lX ka (S j) u a.
Proof.
 intros J A. destruct (lin3xg2_rows.coords n j) as (El & Ek & _).
 exact (lin3yb1_rect.value_is ka (S j) (ds j) _ u a _ (proj1 (Rect j J)) El Ek (base_row j J) (lin3xg2_rows.row_mass n K j) A).
Qed.
Lemma base2 : lin3e27_geo.vL (lamT 1) (kapT ka 1) amK=lin3h68_price.basePriceL true ka.
Proof. pose proof (lin3xg2_rows.base_two n m K Lim) as B. rewrite lin3e41_fin.lam3_T,(lin3e41_fin.kap3K_T ka) in B. exact B. Qed.
Lemma val_two u a : a<=u -> valueAt d2 amK u a=lin3yb1_date.lX ka 0 u a.
Proof.
 intro A. destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & _).
 exact (lin3yb1_rect.value_is ka 0 d2 _ u a _ (proj1 Two) El Ek base2 (lin3x12_line.line_two ka K7) A).
Qed.
Lemma half u : u/2<=u. Proof. apply Nat.Div0.div_le_upper_bound. lia. Qed.
(* marker 0 at the last visit *)
Lemma zero_two : (valueAt d2 amK m 0<=AP (dP d2))%Z.
Proof.
 destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep). rewrite Ep. apply (lin3yb1_zero.cap_root ka m _ K7 (Lim (4*m+11) (le_n _))).
 pose proof (lin3i43_cut.mass_at d2 amK m 0 (proj1 Two) ltac:(lia)) as V. rewrite El,Ek,base2 in V. rewrite V. unfold lin3yb1_date.lG. rewrite <-(lin3x12_line.line_two ka K7). ring.
Qed.
Lemma zero_row j : j<=M -> (valueAt (ds j) (xs j 0) (Mj j-1) 0<=AP (dP (ds j)))%Z.
Proof.
 intro J. destruct (lin3xg2_rows.coords n j) as (El & Ek & Ep). rewrite Ep. rewrite row_mj. change (D (S j)) with (thirdLength (U j)).
 set (u:=U j). pose proof (low j ltac:(lia)) as L. fold u in L. set (t:=(u-1)/4).
 assert (T3:3<=t) by (unfold t;apply (Nat.div_le_lower_bound _ 4 3);lia).
 assert (E:thirdLength u-1=t-3) by (unfold lin3e565_tail.thirdLength,t;pose proof (Nat.div_mod_eq (u-1) 4);pose proof (Nat.mod_upper_bound (u-1) 4 ltac:(lia));
   pose proof (Nat.div_mod_eq (u-9) 4);pose proof (Nat.mod_upper_bound (u-9) 4 ltac:(lia));lia).
 rewrite E. assert (Ok:lin3yb1_date.lOk ka j (4*t)=true) by (apply (proj2 (proj2 (lin3yb1_date.date_line ka m j)));fold u;unfold t;pose proof (Nat.mul_div_le (u-1) 4);lia).
 destruct j as [|j'].
 - destruct (lin3i43_rows.coord2 ka 80 80 0) as (El2 & Ek2 & _).
   exact (zero_dk ka 0 d2 amK _ (ds 0) (xs 0 0) _ t K7 (proj1 Two) El2 Ek2 base2 (lin3x12_line.line_two ka K7) (proj1 (Rect 0 J)) El Ek (base_row 0 J) (lin3xg2_rows.row_mass n K 0) T3 Ok).
 - destruct (lin3xg2_rows.coords n j') as (El1 & Ek1 & _).
   exact (zero_dk ka (S j') (ds j') (xs j' 0) _ (ds (S j')) (xs (S j') 0) _ t K7 (proj1 (Rect j' ltac:(lia))) El1 Ek1 (base_row j' ltac:(lia)) (lin3xg2_rows.row_mass n K j')
     (proj1 (Rect (S j') J)) El Ek (base_row (S j') J) (lin3xg2_rows.row_mass n K (S j')) T3 Ok).
Qed.
(* THE KIND PICKED BY THE NUMBERS *)
Definition tieB (i:nat) : bool := Nat.eqb (U i) (D i).
Definition paidB (i:nat) : bool := Z.leb (tollL (lSz ka i)) (lP ka i (U i)).
Definition ff (j:nat) : lin3f27_link.front->lin3f27_link.front :=
 if tieB (S j) then lin3x20_guard.tieFront3 (qf j) else if paidB (S j) then (fun _=>lin3x12_guard.cutFront (qf j)) else (fun _=>lin3xt3_lcut.dueFront (qf j)).
Definition uu (j:nat) : nat := if tieB (S j) || paidB (S j) then dt Hf qf j else S (dt Hf qf j).
Definition vv (j:nat) : lin3e257_budget.fields := if tieB (S j) || paidB (S j) then cutFields (ds j) (bT j) (Hf j) (qf j) else lin3xt3_lcut.dueOf (ds j) (bT j) (dt Hf qf j).
Definition f2 : lin3f27_link.front->lin3f27_link.front := if paidB 0 then (fun _=>lin3x12_guard.cutFront q2) else (fun _=>lin3xt3_lcut.dueFront q2).
Definition u2 : nat := if paidB 0 then dt2 h2x q2 else S (dt2 h2x q2).
Definition v2 : lin3e257_budget.fields := if paidB 0 then cutFields d2 amK h2x q2 else lin3xt3_lcut.dueOf d2 amK (dt2 h2x q2).
Lemma mass_pos j : (0<lin3ex6u_y01h_rows.rowW ka j)%Z.
Proof. pose proof (lin3xg2_rows.row_mass n K j) as E. pose proof (lin3w11_mass.massR_pos ka (S j) ltac:(lia)). lia. Qed.
Theorem kind_row j : j<=M -> lin3ya3_rows.rowKind n h2x c Hf qf uu vv j (ff j) \/ rowGap ka m (S j).
Proof.
 intro J. pose proof (row_dt j J) as Edt. pose proof (row_mj j) as Emj. pose proof (low (S j) ltac:(lia)) as L49.
 destruct (lin3xg2_rows.coords n j) as (El & Ek & Ep). destruct (lin3xg2_orbit.facts_row n M K EM j J) as (_ & Ra & Li & Co & Dh).
 pose proof (Rect j J) as R. pose proof (lin3i27_grow.baseT_low n d2 ds j) as E0.
 unfold lin3ya3_rows.rowKind,ff,uu,vv. rewrite E0. destruct (tieB (S j)) eqn:Tb;cbn [orb].
 - left. apply Nat.eqb_eq in Tb. assert (Eq:dt Hf qf j=Mj j) by (rewrite Edt,Emj;exact Tb).
   pose proof (lin3xs6_z_xk4_kind.kind_tie n M h2x q2 c Hf qf K Sz Rect j J Eq) as (A & B). rewrite E0 in A,B.
   split;[exact A|]. split;[intros mg fr Mg;destruct (B mg fr Mg) as [G|G];[left|right;left];exact G|]. split;[lia|]. intros _. split;reflexivity.
 - apply Nat.eqb_neq in Tb. assert (Lt:U (S j)<D (S j)) by (pose proof (lin3yb1_date.date_dead ka m (S j));lia).
   assert (Jc:j<=c).
   { destruct (le_lt_dec j c) as [H|H];[exact H|exfalso]. destruct j as [|j'];[lia|]. pose proof (proj1 Ti j' ltac:(lia)) as T1.
     cbn [lin3ex6u_y01h_rows.Mf] in Emj. lia. }
   assert (Big:8*ka+400<=Hf j) by exact (proj2 (proj2 (proj2 Sz)) j Jc).
   pose proof (age_all ka (ds j) (S (S j)) (Hf j) (qf j) Dh Big) as Age.
   assert (Pr:rowPrice (ds j) (xs j 0) (dt Hf qf j)=lP ka (S j) (U (S j))).
   { change (valueAt (ds j) (xs j 0) (dt Hf qf j) (dt Hf qf j/2)=lP ka (S j) (U (S j))). unfold lin3yb1_date.lP. rewrite Edt. exact (val_row j _ _ J (half _)). }
   destruct (paidB (S j)) eqn:Pb.
   + left. apply Z.leb_le in Pb. assert (Tl:(tollL (dP (ds j))<=rowPrice (ds j) (xs j 0) (dt Hf qf j))%Z) by (rewrite Pr,Ep;exact Pb).
     assert (Ltm:dt Hf qf j<Mj j) by (rewrite Edt,Emj;exact Lt). pose proof (zero_row j J) as Un.
     split;[|split;[|split;[lia|intro;lia]]].
     * intros _. apply (lin3xg2_row.pass_cut (ds j) (xs j 0) (S (S j))).
       exact (lin3xg2_row.fit_rect (ds j) (xs j 0) _ _ (Hf j) (qf j) R eq_refl (S (S j)) (Mj j) (proj1 (proj2 Sz) j) El Ra Li Co Age Tl Ltm).
     * intros mg fr Mg. right;right.
       refine (lin3ya8_z_xt0_line.line_tall ka (S (S j)) (ds j) _ _ (Hf j) (qf j) K7 El Ek Ep R (Mj j) mg fr ltac:(lia) (proj1 (proj2 Sz) j) Ra Li Co Age Tl Ltm Un _ _ _);
        [unfold thirdDate;lia|unfold lin3xs6_z_f10_guard.rOK;lia|unfold lin3xs6_z_f10_guard.rOK;lia].
   + apply Z.leb_gt in Pb.
     destruct (Z_lt_ge_dec (AP (lSz ka (S j))) (lP ka (S j) (U (S j)))) as [A|A];[right;left;split;[exact Lt|lia]|].
     destruct (le_lt_dec (D (S j)) (U (S j)+2)) as [Eg|Eg];[right;right;left;split;[exact Lt|split;[lia|exact Eg]]|].
     assert (Qd:qf j=sl (U (S j))) by reflexivity.
     destruct (Nat.eq_dec (qf j) 3) as [Q|Q];[right;right;right;left;split;[exact Lt|split;[lia|rewrite <-Qd;exact Q]]|].
     assert (Q3:qf j<=3) by exact (proj1 (proj2 Sz) j).
     assert (Du:lin3xt3_lrows.dueKind (S j) (ds j) (xs j 0) (thirdDate (Hf j)+qf j) (qf j) \/ rowGap ka m (S j)).
     { unfold lin3xt3_lrows.dueKind. change (thirdDate (Hf j)+qf j) with (dt Hf qf j). rewrite Pr,Ep. change (PL ka (S (S (S j)))) with (lSz ka (S j)).
       destruct (Nat.eq_dec (qf j) 1) as [Q1|Q1].
       - destruct (Z_lt_ge_dec (352*4^Z.of_nat (lSz ka (S j))) (15*chargeAt (lSz ka (S j)) (lP ka (S j) (U (S j))))) as [H|H].
         + right;right;right;right;left. split;[exact Lt|split;[lia|split;[rewrite <-Qd;exact Q1|exact H]]].
         + destruct (le_lt_dec j 0) as [J0|J0];[left;left;split;[exact Q1|split;[lia|split;[lia|split;[lia|left;lia]]]]|].
           destruct (Z_lt_ge_dec (112*4^Z.of_nat (lSz ka (S j))) (15*chargeAt (lSz ka (S j)) (lP ka (S j) (U (S j))))) as [H2|H2].
           * right;right;right;right;right. split;[exact Lt|split;[lia|split;[rewrite <-Qd;exact Q1|split;[lia|exact H2]]]].
           * left;left. split;[exact Q1|split;[lia|split;[lia|split;[lia|right;lia]]]].
       - left;right. split;[lia|lia]. }
     destruct Du as [Du|G];[left|right;exact G].
     assert (V8:(4^Z.of_nat (dP (ds j))<=8*rowPrice (ds j) (xs j 0) (dt Hf qf j))%Z).
     { rewrite Pr,Ep. destruct (proj1 (proj2 (lin3yb1_date.date_line ka m (S j)))) as [E|E];[lia|].
       exact (eighth _ (lin3yb1_date.lCeil ka (S j)) _ (lin3w11_rows.size_ge ka (S j) K7) eq_refl E). }
     destruct (lin3yb1_paid.next_paidW ka (S j) (ds j) (xs j 0) _ (dt Hf qf j) K7 (proj1 R) El Ek Ep (base_row j J) (mass_pos j) ltac:(lia) V8) as (Tl & _ & Fi).
     assert (Ltm:S (thirdDate (Hf j)+qf j)<Mj j-1) by (change (thirdDate (Hf j)+qf j) with (dt Hf qf j);rewrite Edt,Emj;lia).
     assert (Gd:qf j=1 -> lin3e774_residue.middle (dP (ds j)) (rowPrice (ds j) (xs j 0) (thirdDate (Hf j)+qf j)) ->
       lin3e774_land.good (dP (ds j)) (dh (ds j)) (lin3e774_residue.startT (dP (ds j)) (rowPrice (ds j) (xs j 0) (thirdDate (Hf j)+qf j)))).
     { intros Q1 Mi. destruct Du as [(_ & _ & _ & _ & [X|X])|([X|X] & _)];[|exfalso;exact (lin3xt3_lorbit.no_middle _ _ X Mi)|lia|lia].
       assert (j=0) by lia. subst j. set (x:=thirdDate (Hf 0)+qf 0) in *. revert Mi.
       apply (lin3e774_third.third_good ka (rowPrice (ds 0) (xs 0 0) x) ltac:(clear - K;lia)).
       pose proof (lin3i37_row.marked_age (ds 0) (xs 0 0) x 2 (proj1 R) Co El (age_all ka _ 2 _ _ Dh Big)) as Mk.
       specialize (Mk x (x/2) (le_n _) (le_n _)). assert (E1:dh (ds 0)=ka+9) by reflexivity. rewrite E1 in Mk. assert (E2:forall a:Z,a=dc (ds 0) -> a=dc (lin3h36_four.e4 ka 0)) by (intros a Ha;exact Ha). apply E2 in Mk. clear - Mk.
       assert (E3:forall d r v,rowPrice d r v=valueAt d r v (v/2)) by reflexivity. rewrite E3. revert Mk. generalize (valueAt (ds 0) (xs 0 0) x (x/2)). intros y Mk. rewrite Mk. unfold lin3h36_four.e4,lin3e41_fin.d4K,lin3e41_tow.dc. reflexivity. }
     split;[|split;[|split;[rewrite Edt,Emj;lia|intro;lia]]].
     * intros _. apply lin3ya3_rows.end_pass. apply lin3ya3_rows.end_one.
       exact (lin3xt3_lorbit.one_due n K (S (S j)) (ds j) _ (xs j) (Hf j) (qf j) (Mj j) (dP (ds j)) (lin3e570_row.rowIn (ds j) (xs j 0)) (S j) ltac:(lia) El Ek Ep R Ra Li Co (lin3xt3_lorbit.row_money n j) Age ltac:(unfold thirdDate;lia) ltac:(lia) Du Gd Tl Fi eq_refl (fun v _=>eq_refl)).
     * intros mg fr Mg. left.
       pose proof (lin3ya8_z_xt3_lfree.due_free n K (S (S j)) (ds j) _ (xs j) (Hf j) (qf j) (Mj j-1) (S j) mg fr ltac:(lia) El Ek Ep R Ra Li Co (lin3xt3_lorbit.row_money n j) Age ltac:(unfold thirdDate;lia) Ltm Du Tl Fi (zero_row j J) Mg) as F.
       replace (S (Mj j-1)) with (Mj j) in F by lia. exact F.
Qed.
Theorem kind_two : lin3ya3_rows.twoKind n m h2x q2 u2 v2 f2 \/ rowGap ka m 0.
Proof.
 destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep). pose proof two_dt as Edt. pose proof (low 0 ltac:(lia)) as L49.
 assert (Lt0:U 0<D 0) by (change (D 0) with (S m);lia).
 assert (Big:8*ka+400<=h2x) by exact (proj1 (proj2 (proj2 Sz))).
 pose proof (age_all ka d2 1 h2x q2 (lin3xg2_orbit.two_size n K) Big) as Age.
 assert (Pr:rowPrice d2 amK (dt2 h2x q2)=lP ka 0 (U 0)).
 { change (valueAt d2 amK (dt2 h2x q2) (dt2 h2x q2/2)=lP ka 0 (U 0)). unfold lin3yb1_date.lP. rewrite Edt. exact (val_two _ _ (half _)). }
 unfold lin3ya3_rows.twoKind,f2,u2,v2. destruct (paidB 0) eqn:Pb.
 - left. apply Z.leb_le in Pb. assert (Tl:(tollL (dP d2)<=rowPrice d2 amK (dt2 h2x q2))%Z) by (rewrite Pr,Ep;exact Pb).
   split;[exact (lin3ya3_rows.end_cut d2 amK 1 h2x q2 m (lin3xg2_orbit.fit_two n M m h2x q2 c Hf qf K Ch Sz Two Tl))|].
   split;[|rewrite Edt;lia].
   intros mg fr Mg. right;right.
   refine (lin3ya8_z_xt0_line.line_tall ka 1 d2 _ _ h2x q2 K7 El Ek Ep Two (S m) mg fr ltac:(lia) (proj1 Sz) (lin3xg2_orbit.two_rapid n K) (lin3i37_inst.lined_d3 ka 80 80 0 K7) (lin3xg2_orbit.compatible_two n K) Age Tl _ _ _ _ _).
   + change (thirdDate h2x+q2) with (dt2 h2x q2). rewrite Edt. lia.
   + replace (S m-1) with m by lia. exact zero_two.
   + unfold thirdDate. lia.
   + unfold lin3xs6_z_f10_guard.rOK. lia.
   + unfold lin3xs6_z_f10_guard.rOK. lia.
 - apply Z.leb_gt in Pb.
   destruct (Z_lt_ge_dec (AP (lSz ka 0)) (lP ka 0 (U 0))) as [A|A];[right;left;split;[exact Lt0|lia]|].
   destruct (le_lt_dec (D 0) (U 0+2)) as [Eg|Eg];[right;right;left;split;[exact Lt0|split;[lia|exact Eg]]|].
   assert (Qd:q2=sl (U 0)) by reflexivity.
   destruct (Nat.eq_dec q2 3) as [Q|Q];[right;right;right;left;split;[exact Lt0|split;[lia|rewrite <-Qd;exact Q]]|].
   assert (Q3:q2<=3) by exact (proj1 Sz).
   assert (Du:lin3xt3_lrows.dueKind 0 d2 amK (thirdDate h2x+q2) q2 \/ rowGap ka m 0).
   { unfold lin3xt3_lrows.dueKind. change (thirdDate h2x+q2) with (dt2 h2x q2). rewrite Pr,Ep. change (PL ka 2) with (lSz ka 0).
     destruct (Nat.eq_dec q2 1) as [Q1|Q1].
     - destruct (Z_lt_ge_dec (352*4^Z.of_nat (lSz ka 0)) (15*chargeAt (lSz ka 0) (lP ka 0 (U 0)))) as [H|H].
       + right;right;right;right;left. split;[exact Lt0|split;[lia|split;[rewrite <-Qd;exact Q1|exact H]]].
       + left;left. split;[exact Q1|split;[lia|split;[lia|split;[lia|left;lia]]]].
     - left;right. split;[lia|lia]. }
   destruct Du as [Du|G];[left|right;exact G].
   assert (Mp:(0<lin3h68_price.basePriceL true ka)%Z) by (pose proof (lin3x12_line.line_two ka K7);pose proof (lin3w11_mass.massR_pos ka 0 ltac:(lia));lia).
   assert (V8:(4^Z.of_nat (dP d2)<=8*rowPrice d2 amK (dt2 h2x q2))%Z).
   { rewrite Pr,Ep. destruct (proj1 (proj2 (lin3yb1_date.date_line ka m 0))) as [E|E];[lia|].
     exact (eighth _ (lin3yb1_date.lCeil ka 0) _ (lin3w11_rows.size_ge ka 0 K7) eq_refl E). }
   destruct (lin3yb1_paid.next_paidW ka 0 d2 amK _ (dt2 h2x q2) K7 (proj1 Two) El Ek Ep base2 Mp ltac:(lia) V8) as (Tl & _ & Fi).
   assert (Ltm:S (thirdDate h2x+q2)<m) by (change (thirdDate h2x+q2) with (dt2 h2x q2);rewrite Edt;change (D 0) with (S m) in Eg;lia).
   assert (Gd:lin3e774_residue.middle (dP d2) (rowPrice d2 amK (thirdDate h2x+q2)) -> lin3e774_land.good (dP d2) (dh d2) (lin3e774_residue.startT (dP d2) (rowPrice d2 amK (thirdDate h2x+q2)))).
   { apply (lin3e786_good.second_good ka (rowPrice d2 amK (thirdDate h2x+q2)) ltac:(clear - K;lia)).
     exact (lin3i37_row.marked_age d2 amK (thirdDate h2x+q2) 1 (proj1 Two) (lin3xg2_orbit.compatible_two n K) eq_refl Age _ _ (le_n _) (le_n _)). }
   split;[|split;[|rewrite Edt;change (D 0) with (S m) in Eg;lia]].
   + apply lin3ya3_rows.end_one.
     exact (lin3xt3_lorbit.one_due n K 1 d2 _ (fun u:nat=>@lin3h22_values.amountAt true ka u) h2x q2 m (dP d2) (lin3e570_row.rowIn d2 amK) 0 ltac:(lia) El Ek Ep Two (lin3xg2_orbit.two_rapid n K)
       (lin3i37_inst.lined_d3 ka 80 80 0 K7) (lin3xg2_orbit.compatible_two n K) (lin3xt3_lorbit.two_money n) Age ltac:(unfold thirdDate;lia) Ltm Du (fun _=>Gd) Tl Fi eq_refl (fun v _=>eq_refl)).
   + intros mg fr Mg. left.
     exact (lin3ya8_z_xt3_lfree.due_free n K 1 d2 _ (fun u:nat=>@lin3h22_values.amountAt true ka u) h2x q2 m 0 mg fr ltac:(lia) El Ek Ep Two (lin3xg2_orbit.two_rapid n K)
       (lin3i37_inst.lined_d3 ka 80 80 0 K7) (lin3xg2_orbit.compatible_two n K) (lin3xt3_lorbit.two_money n) Age ltac:(unfold thirdDate;lia) Ltm Du Tl Fi zero_two Mg).
Qed.
(* THE LAST FRONT: the top three rows are tied at 838, 207, 49 (residues 1, 2, 0 of the slot) *)
Lemma last_split (g:nat->lin3f27_link.front->lin3f27_link.front) a : forall b i f,lin3xg2_free.lastG g i (a+b) f=lin3xg2_free.lastG g (i+a) b (lin3xg2_free.lastG g i a f).
Proof. induction a as [|a IH];intros b i f;[rewrite Nat.add_0_r;reflexivity|]. cbn [Nat.add lin3xg2_free.lastG]. rewrite IH. f_equal. lia. Qed.
Theorem front_top f0 : lin3xg2_free.lastG ff 0 (S M) (f2 f0)=lin3f27_link.F1.
Proof.
 destruct Tp as (E7 & M7 & E6 & M6 & E5 & M5).
 assert (A:forall j,S j=ka-7 \/ S j=ka-6 \/ S j=ka-5 -> ff j=lin3x20_guard.tieFront3 (qf j)).
 { intros j H. unfold ff,tieB. replace (Nat.eqb (U (S j)) (D (S j))) with true;[reflexivity|]. symmetry. apply Nat.eqb_eq. destruct H as [H|[H|H]];rewrite H;lia. }
 replace (S M) with ((M-2)+3) by lia. rewrite last_split. cbn [lin3xg2_free.lastG]. replace (0+(M-2)) with (M-2) by lia.
 rewrite (A (M-2)),(A (S (M-2))),(A (S (S (M-2)))) by lia.
 assert (Q1:qf (M-2)=1) by (unfold lin3yb1_date.sf;replace (S (M-2)) with (ka-7) by lia;rewrite E7;reflexivity).
 assert (Q2:qf (S (M-2))=2) by (unfold lin3yb1_date.sf;replace (S (S (M-2))) with (ka-6) by lia;rewrite E6;reflexivity).
 assert (Q0:qf (S (S (M-2)))=0) by (unfold lin3yb1_date.sf;replace (S (S (S (M-2)))) with (ka-5) by lia;rewrite E5;reflexivity).
 rewrite Q1,Q2,Q0. generalize (lin3xg2_free.lastG ff 0 (M-2) (f2 f0)). intros [| |];reflexivity.
Qed.
(* ALL ROWS *)
Theorem kinds_all a : a<=S M -> (forall j,j<a -> lin3ya3_rows.rowKind n h2x c Hf qf uu vv j (ff j)) \/ exists j,j<a /\ rowGap ka m (S j).
Proof.
 induction a as [|a IH];intro A;[left;intros;lia|]. destruct (IH ltac:(lia)) as [H|(j & J & G)];[|right;exists j;split;[lia|exact G]].
 destruct (kind_row a ltac:(lia)) as [Ka|G];[left|right;exists a;split;[lia|exact G]]. intros j J. destruct (Nat.eq_dec j a) as [->|N];[exact Ka|apply H;lia].
Qed.
Hypothesis Room : forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q.
Variables CR QE : nat.
Hypothesis Late : CR<S QE.
Hypothesis Gz : growthZ (Z.of_nat (P0K ka)) M (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Z.of_nat (Mj j)).
Theorem rows_or : lin3ya7_rest.rowsGiven n m CR QE \/ exists i,i+5<=ka /\ rowGap ka m i.
Proof.
 destruct kind_two as [K2|G];[|right;exists 0;split;[lia|exact G]].
 destruct (kinds_all (S M) (le_n _)) as [Kd|(j & J & G)];[left|right;exists (S j);split;[lia|exact G]].
 exact (lin3ya3_rows.rows_given n M m h2x q2 c Hf qf u2 v2 uu vv K EM Lf Lim Room Ch Sz Ti Rect Two f2 ff K2 (fun j J=>Kd j ltac:(lia)) CR QE Late Gz front_top).
Qed.
End Kind.
