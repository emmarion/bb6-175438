(* lin3ya3_kinds, by hand (stage lin3ya3): THE KINDS OF A ROW as instances of lin3ya3_rows.rowKind / twoKind.
   kind_of   : every kindL of lin3xt0 (paid, tied, tall) is a rowKind at the table's date.
   due_any   : ONE UNPAID ROW of any table index i (0 = row two): crossed (first date odd, price at most AP) or spent (date 2 mod 4): its end and its guard, from its rectangle and lin3xt3_lrows.dueNum.
   two_kind, two_due, row_due : row two paid or tall; row two unpaid; row j+3 unpaid.
   Date 0 mod 4 unpaid is not covered (as in lin3xt3).  No level, no step bound. *)
From L3 Require lin3e227_relay lin3e27_geo lin3e38_lvl lin3e40_w4 lin3e227_upper lin3e9_unit lin3e318_three lin3e39_inst lin3e41_fin lin3e41_tow lin3e565_seed lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e579_speed lin3e695_drop lin3e774_land lin3e774_residue lin3e774_third lin3e786_good lin3ex6_open lin3ex6u_c_i40_toll lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3h05_origin lin3h17_e546_gate lin3h22_values lin3h32_rows lin3h36_four lin3h68_price lin3i27_grow lin3i31_tower lin3i37_inst lin3i37_row lin3i38_kept lin3i40_toll lin3i43_cut lin3i43_rows lin3w11_mass lin3x12_guard lin3x12_line lin3x17_row lin3x20_guard lin3x21_safe lin3xe5_rows lin3xg2_orbit lin3xg2_row lin3xg2_rows lin3xk4_rows lin3xs6_z_x12_guard lin3xs6_z_xk4_kind lin3xt3_lcut lin3xt3_lorbit lin3xt3_lrows lin3ya8_z_xt0_lkind lin3ya8_z_xt3_lfree.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3h17_e546_gate lin3h22_values lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3ya3_rows.
Import ListNotations.
Unset Nia Cache.
Unset Lia Cache.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation stackV := lin3i36_visit.stackV.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation callG := lin3i36_line.callG.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation goodAt d y := (lin3e774_residue.middle (dP d) y -> lin3e774_land.good (dP d) (dh d) (lin3e774_residue.startT (dP d) y)).
(* 1. one unpaid row, any index *)
Section Due.
Variables (n i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q mz:nat).
Local Notation ka := (level n).
Local Notation x := (thirdDate h+q).
Hypothesis K : 9<=ka<=ka.
Hypothesis I : S i<=ka.
Hypothesis El : dlam d=lamT (S i).
Hypothesis Ek : dkap d=kapT ka (S i).
Hypothesis Ep : dP d=PL ka (S (S i)).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) (5+2*h).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Mny : (4*dM d<=4^Z.of_nat (dP d))%Z.
Hypothesis Dh : dh d<=4*ka+20.
Hypothesis Big : 8*ka+400<=h.
Hypothesis B : lin3e27_geo.vL (lamT (S i)) (kapT ka (S i)) (xs 0)=W.
Hypothesis Ma : (16336*W=lin3w11_mass.massR ka i)%Z.
Hypothesis N : lin3xt3_lrows.dueNum ka i x q mz.
Hypothesis Gd : q=1 -> i<=1 -> goodAt d (rowPrice d (xs 0) x).
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Lemma high_toll u a : a<=u -> lin3x12_line.highL ka i u a -> (tollL (dP d)<=valueAt d (xs 0) u a)%Z.
Proof.
 intros A H. pose proof (lin3x12_line.high_line ka i _ _ _ K7 Ma H) as G. apply (lin3i43_cut.toll_at d (xs 0) u a W (proj1 R)).
 - rewrite Ep. exact (lin3e38_lvl.regPL ka (S (S i)) ltac:(clear - K;lia)).
 - rewrite El. exact (lin3e40_w4.lamT_ge (S i)).
 - rewrite El,Ek,Ep. exact (lin3i40_toll.kap_const ka (S i) ltac:(clear - K;lia)).
 - exact A.
 - rewrite El,Ek. exact B.
 - rewrite El,Ep. exact G.
Qed.
Let Half u : u/2<=u. Proof. apply Nat.Div0.div_le_upper_bound. clear. lia. Qed.
Let Age : S (dh d)<=lin3e579_speed.speed (S i)*(x-x/2) := age_all ka d (S i) h q Dh Big.
Let Low : 2*(8*ka+64+8*S i)<=x. Proof. unfold thirdDate. clear - Big I. lia. Qed.
Let Fa := lin3xt3_lrows.due_any n K i d (xs 0) x q mz W (proj1 R) El Ek Ep B Ma N.
Let Tl : (tollL (dP d)<=rowPrice d (xs 0) (S x))%Z := high_toll (S x) (S x/2) (Half _) (proj1 N).
Let Fi : exists jT,jT+1<=S x/2 /\ (tollL (dP d)<=valueAt d (xs 0) (S x) jT)%Z.
Proof. destruct (proj1 (proj2 N)) as (jT & A & H). exists jT. split;[exact A|]. apply high_toll;[pose proof (Half (S x)) as X;clear - A X;lia|exact H]. Qed.
Theorem due_end mm : S x<mm -> rowEnd d (xs 0) h (S x) mm (lin3xt3_lcut.dueOf d (xs 0) x).
Proof.
 intro Lt. apply end_one. refine (lin3xt3_lorbit.one_due n K (S i) d W xs h q mm _ _ i I El Ek Ep R Ra Li Co Mny Age Low Lt (proj2 Fa) _ Tl Fi eq_refl (fun v _=>eq_refl)).
 intro Q. destruct (proj2 Fa) as [(_ & _ & _ & _ & [X|X])|([X|X] & _)].
 - exact (Gd Q X).
 - intro Mi. destruct (lin3xt3_lorbit.no_middle _ _ X Mi).
 - rewrite Q in X. discriminate X.
 - rewrite Q in X. discriminate X.
Qed.
Theorem due_link : lin3ya8_z_xt0_lkind.rowLink d (xs 0) (S x) (S mz) (lin3xt3_lcut.dueOf d (xs 0) x) (fun _=>lin3xt3_lcut.dueFront q).
Proof.
 intros mg fr Mg. left. refine (lin3ya8_z_xt3_lfree.due_free n K (S i) d W xs h q mz i mg fr I El Ek Ep R Ra Li Co Mny Age Low (proj1 Fa) (proj2 Fa) Tl Fi _ Mg).
 exact (lin3x12_line.zero_line ka i d _ _ W K7 (proj1 R) El Ek Ep B Ma (proj1 (proj2 (proj2 N)))).
Qed.
End Due.
(* 2. the rows of the table *)
Section Kinds.
Variables (n M m h2x q2 c:nat) (Hf qf:nat->nat) (u2:nat) (v2:lin3e257_budget.fields) (uu:nat->nat) (vv:nat->lin3e257_budget.fields).
Local Notation ka := (level n).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation Mj := (Mf h2x Hf).
Local Notation rowKind := (lin3ya3_rows.rowKind n h2x c Hf qf uu vv).
Local Notation twoKind := (lin3ya3_rows.twoKind n m h2x q2 u2 v2).
Hypothesis K : 9<=ka<=ka.
Hypothesis EM : ka=M+6.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Ch : lin3xg2_rows.rowChainG M m h2x q2 c Hf qf.
Hypothesis Sz : rowSizes ka h2x q2 c Hf qf.
Hypothesis Rect : forall j,j<=M -> lin3x17_row.rowRect (ds j) (lin3ex6u_y01h_rows.rowW ka j) (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)) (8+4*Hf j+qf j) (5+2*Hf j).
Hypothesis Two : lin3x17_row.rowRect d2 (lin3h32_rows.W2 ka) (fun u:nat=>@lin3h22_values.amountAt true ka u) (lin3ex6u_y01h_rows.U2 h2x q2) (lin3ex6u_y01h_rows.K2 h2x).
(* paid, tied, tall *)
Theorem kind_of j f : j<=M -> uu j=dt Hf qf j -> vv j=cutFields (ds j) (bT j) (Hf j) (qf j) -> lin3ya8_z_xt0_lkind.kindL n h2x c Hf qf j f -> rowKind j f.
Proof.
 intros J Eu Ev (A & B). unfold lin3ya3_rows.rowKind. rewrite Eu,Ev. split;[exact A|]. split;[exact B|]. split;[exact (conj (le_n _) (proj1 (proj2 Ch) j J))|]. intros _. exact (conj eq_refl eq_refl).
Qed.
Theorem two_kind f : u2=dt2 h2x q2 -> v2=cutFields d2 amK h2x q2 ->
 (tollL (dP d2)<=rowPrice d2 amK (dt2 h2x q2))%Z -> lin3ya8_z_xt0_lkind.rowLink d2 amK (thirdDate h2x+q2) (S m) (cutFields d2 amK h2x q2) f -> twoKind f.
Proof.
 intros -> -> Tl L. split;[|split;[exact L|exact (conj (le_n _) (proj1 Ch))]].
 exact (end_cut d2 amK 1 h2x q2 m (lin3xg2_orbit.fit_two n M m h2x q2 c Hf qf K Ch Sz Two Tl)).
Qed.
(* row two unpaid *)
Theorem two_due : u2=S (dt2 h2x q2) -> v2=lin3xt3_lcut.dueOf d2 amK (dt2 h2x q2) -> lin3xt3_lrows.dueNum ka 0 (dt2 h2x q2) q2 m -> twoKind (fun _=>lin3xt3_lcut.dueFront q2).
Proof.
 intros -> -> N. destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep). pose proof (lin3xg2_rows.base_two n m K Lim) as B. rewrite lin3e41_fin.lam3_T,(lin3e41_fin.kap3K_T ka) in B.
 assert (K7:7<=ka) by (clear - K;lia). assert (Big:8*ka+400<=h2x) by exact (proj1 (proj2 (proj2 Sz))).
 pose proof (lin3xg2_orbit.two_rapid n K) as Ra. pose proof (lin3i37_inst.lined_d3 ka 80 80 0 K7) as Li. pose proof (lin3xg2_orbit.compatible_two n K) as Co. pose proof (lin3xg2_orbit.two_size n K) as Dh.
 pose proof (lin3xt3_lorbit.two_money n) as Mny. pose proof (lin3x12_line.line_two ka K7) as Ma.
 assert (Gd:goodAt d2 (rowPrice d2 amK (thirdDate h2x+q2))).
 { apply (lin3e786_good.second_good ka (rowPrice d2 amK (thirdDate h2x+q2)) ltac:(clear - K;lia)).
   exact (lin3i37_row.marked_age d2 amK (thirdDate h2x+q2) 1 (proj1 Two) Co eq_refl (age_all ka d2 1 h2x q2 Dh Big) _ _ (le_n _) (le_n _)). }
 pose proof (proj2 (proj2 (proj2 (proj2 N)))) as Lt. pose proof Two as R2. pose proof (lin3ex6u_c_i40_toll.base_mass _ _ _ _ _ Two) as B2. rewrite El,Ek in B2. rewrite (eq_trans (eq_sym B2) B) in R2.
 split;[|split;[|split;[clear;lia|exact Lt]]].
 - exact (due_end n 0 d2 _ (fun u:nat=>@lin3h22_values.amountAt true ka u) h2x q2 m K ltac:(clear - K;lia) El Ek Ep R2 Ra Li Co Mny Dh Big B Ma N (fun _ _=>Gd) m Lt).
 - exact (due_link n 0 d2 _ (fun u:nat=>@lin3h22_values.amountAt true ka u) h2x q2 m K ltac:(clear - K;lia) El Ek Ep R2 Ra Li Co Mny Dh Big B Ma N).
Qed.
(* row j+3 unpaid *)
Theorem row_due j : j<=c -> uu j=S (dt Hf qf j) -> vv j=lin3xt3_lcut.dueOf (ds j) (bT j) (dt Hf qf j) -> lin3xt3_lrows.dueNum ka (S j) (dt Hf qf j) (qf j) (Mj j-1) -> rowKind j (fun _=>lin3xt3_lcut.dueFront (qf j)).
Proof.
 intros J Eu Ev N. assert (JM:j<=M) by (pose proof (proj2 (proj2 Ch)) as CM;clear - J CM;lia). assert (K7:7<=ka) by (clear - K;lia).
 assert (Big:8*ka+400<=Hf j) by exact (proj2 (proj2 (proj2 Sz)) j J).
 destruct (lin3xg2_rows.coords n j) as (El & Ek & Ep). destruct (lin3xg2_orbit.facts_row n M K EM j JM) as (_ & Ra & Li & Co & Dh). pose proof (Rect j JM) as R.
 pose proof (eq_sym (lin3i27_grow.baseT_low n d2 ds j)) as E0. pose proof (lin3xk4_rows.row_base n M Hf qf Rect j JM) as B. pose proof (lin3xg2_rows.row_mass n K j) as Ma.
 pose proof (lin3xt3_lorbit.row_money n j) as Mny. pose proof (proj2 (proj2 (proj2 (proj2 N)))) as Lt.
 assert (Gd:qf j=1 -> S j<=1 -> goodAt (ds j) (rowPrice (ds j) (bT j) (thirdDate (Hf j)+qf j))).
 { intros _ J1. assert (j=0) by (clear - J1;lia). subst j. set (x:=thirdDate (Hf 0)+qf 0).
   apply (lin3e774_third.third_good ka (rowPrice (ds 0) (bT 0) x) ltac:(clear - K;lia)).
   pose proof (lin3i37_row.marked_age (ds 0) (bT 0) x 2 (proj1 R) Co El (age_all ka _ 2 _ _ Dh Big)) as Mk.
   specialize (Mk x (x/2) (le_n _) (le_n _)). assert (E1:dh (ds 0)=ka+9) by reflexivity. rewrite E1 in Mk. assert (E2:forall a:Z,a=dc (ds 0) -> a=dc (lin3h36_four.e4 ka 0)) by (intros a Ha;exact Ha). apply E2 in Mk. clear - Mk.
   assert (E3:forall d r v,rowPrice d r v=valueAt d r v (v/2)) by reflexivity. rewrite E3. revert Mk. generalize (valueAt (ds 0) (bT 0) x (x/2)). intros y Mk. rewrite Mk. unfold lin3h36_four.e4,lin3e41_fin.d4K,lin3e41_tow.dc. reflexivity. }
 change (dt Hf qf j) with (thirdDate (Hf j)+qf j) in *. unfold lin3ya3_rows.rowKind. rewrite Eu,Ev. rewrite <-E0 in B,Gd |- *.
 split;[|split;[|split]].
 - intros _. apply end_pass. exact (due_end n (S j) (ds j) _ _ (Hf j) (qf j) (Mj j-1) K ltac:(clear - JM EM;lia) El Ek Ep R Ra Li Co Mny Dh Big B Ma N Gd (Mj j) ltac:(clear - Lt;lia)).
 - pose proof (due_link n (S j) (ds j) _ _ (Hf j) (qf j) (Mj j-1) K ltac:(clear - JM EM;lia) El Ek Ep R Ra Li Co Mny Dh Big B Ma N) as L.
   replace (S (Mj j-1)) with (Mj j) in L by (clear - Lt;lia). exact L.
 - change (dt Hf qf j) with (thirdDate (Hf j)+qf j). clear - Lt. lia.
 - intro C. exfalso. clear - C J. lia.
Qed.
End Kinds.
