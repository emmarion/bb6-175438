(* lin3ya3_tab, by hand (stage lin3ya3): THE NUMBER TEST OF THE LINE'S ROWS, ONE KIND PER ROW, as a tableGiven table (lin3ya7_rest).
   rowsR e2 e : base of lin3xt0 (lin3ya8_z_xt0_ltab.baseLT: any chain, tied rows by their dates), and each cut row by its kind: e j=false paid or tall (cutLT), e j=true unpaid (lin3ya8_z_xt3_lnum.stateT true); front by the kinds.  e2 is row two.
   rowsA      : the kind picked by the test: paid or tall if the numbers say so, else unpaid.
   tableU U   : the kinds as a list (0 = row two, S j = row j+3), as in lin3xt3_level.
   keep_tall  : rowsA contains rowsL of lin3xt0 (so rowsK and what lies below it).
   No level, no step bound. *)
From L3 Require lin3e227_upper lin3e41_fin lin3e41_tow lin3e565_seed lin3e570_ready lin3e570_row lin3ex6_open lin3ex6u_y01h_rows lin3f27_link lin3h05_origin lin3h17_e546_gate lin3h22_values lin3h32_rows lin3i27_grow lin3i31_tower lin3i38_kept lin3x12_guard lin3x17_row lin3x20_guard lin3xg2_free lin3xg2_num lin3xg2_rows lin3xt3_lcut lin3xt3_lrows lin3xt3_level lin3w48_c_y01g_num lin3ya0_width lin3ya7_rest lin3ya8_z_xt0_lkind lin3ya8_z_xt0_lrow lin3ya8_z_xt0_ltab lin3ya8_z_xt3_lnum lin3xe5_rows lin3xt0_ltab.
From Coq Require Import List Arith Lia ZArith NArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e35_kap lin3e41_tow lin3e20_zone lin3y01h_cap lin3ex6u_y01h_free lin3ex6u_base lin3xe5_num lin3ya0_z_xe5_num lin3xf2_num lin3ya0_z_xf2_num lin3xg2_dates lin3xg2_level lin3ya3_rows lin3ya3_kinds.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Local Notation F1 := lin3f27_link.F1.
Local Notation frontOf := lin3xt3_lcut.frontOf.
Local Notation dateOf := lin3xt3_lcut.dateOf.
Local Notation wordOf := lin3xt3_lcut.wordOf.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Notation cutLT := lin3ya8_z_xt0_ltab.cutLT.
Local Notation stateT := lin3ya8_z_xt3_lnum.stateT.
Section Tests.
Variables (ka M c:nat) (X m hx qx:Z) (D:list Z).
Definition cutOr (b:bool) (i:nat) (u q mu:Z) : bool := if b then stateT ka X true i u q mu else cutLT ka X i u mu.
Definition ffR (e:nat->bool) (j:nat) : lin3f27_link.front->lin3f27_link.front := if kindZ hx D j then (fun _=>frontOf (e j) (qfOf D j)) else lin3x20_guard.tieFront3 (qfOf D j).
Definition frontR (e2:bool) (e:nat->bool) : bool := match lin3xg2_free.lastG (ffR e) 0 (S M) (frontOf e2 (Z.to_nat qx)) with F1 => true | _ => false end.
Definition numsR (e2:bool) (e:nat->bool) : bool := cutOr e2 0 (9+4*hx+qx) qx m &&& allZ (fun j=>if kindZ hx D j then cutOr (e j) (S j) (tz D j) (qzOf D j) (mz hx D j-1)%Z else true) (List.seq 0 (S c)).
Definition rowsR (e2:bool) (e:nat->bool) (C Q:Z) : bool := lin3ya8_z_xt0_ltab.baseLT ka M c X m hx qx D C Q &&& frontR e2 e &&& numsR e2 e.
(* the kind picked by the numbers *)
Definition pick2 : bool := negb (cutLT ka X 0 (9+4*hx+qx) m).
Definition pick (j:nat) : bool := if Nat.leb j c then (if kindZ hx D j then negb (cutLT ka X (S j) (tz D j) (mz hx D j-1)%Z) else false) else false.
Definition rowsA (C Q:Z) : bool := rowsR pick2 pick C Q.
Theorem keep_tall C Q : lin3ya8_z_xt0_lrow.rowsL ka M c X m hx qx D C Q=true -> rowsA C Q=true.
Proof.
 unfold lin3ya8_z_xt0_lrow.rowsL,lin3ya8_z_xt0_lrow.numsL,rowsA,rowsR,numsR,lin3ya8_z_xt0_ltab.baseLT. rewrite !lazy_and.
 intros (((((Ch & Sz) & Ti) & Gr) & Fr) & (((T2 & T3) & C2) & Cu)).
 assert (P2:pick2=false) by (unfold pick2;rewrite C2;reflexivity).
 assert (P:forall j,pick j=false).
 { intro j. unfold pick. destruct (Nat.leb j c) eqn:J;[|reflexivity]. apply Nat.leb_le in J. destruct (kindZ hx D j) eqn:E;[|reflexivity].
   pose proof (all_seq _ _ _ Cu j ltac:(clear - J;lia)) as F. cbv beta in F. rewrite E in F. rewrite F. reflexivity. }
 assert (FF:forall a i fr,lin3xg2_free.lastG (ffR pick) i a fr=lin3xf2_free.lastM (kindZ hx D) (qfOf D) i a fr).
 { induction a as [|a IH];intros i fr;[reflexivity|]. cbn [lin3xg2_free.lastG lin3xf2_free.lastM]. rewrite IH. f_equal. unfold ffR,lin3xf2_free.frontAtM. rewrite P. destruct (kindZ hx D i);reflexivity. }
 split;[split;[tauto|]|split].
 - unfold frontR. rewrite FF,P2. exact Fr.
 - rewrite P2. exact C2.
 - apply lin3xt0_ltab.all_of. intros j J. rewrite P. pose proof (all_seq _ _ _ Cu j ltac:(clear - J;lia)) as F. exact F.
Qed.
End Tests.
Section Meaning.
Variables (n M c m:nat) (mZ hx qx:Z) (D:list Z) (C Q:Z) (e2:bool) (e:nat->bool).
Local Notation ka := (level n).
Local Notation X := (lin3w48_c_y01g_num.scaleZ (level n)).
Local Notation h2x := (Z.to_nat hx).
Local Notation q2 := (Z.to_nat qx).
Local Notation Hf := (HfOf D).
Local Notation qf := (qfOf D).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (lin3i31_tower.dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Hypothesis K : 9<=ka<=ka.
Hypothesis EM : Z.of_nat m=mZ.
Hypothesis Qx : (0<=qx<=3)%Z.
Hypothesis KM : ka=M+6.
Hypothesis Lf : lin3ex6_open.openReady ka.
Hypothesis Lim : forall Q0,Q0<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q0.
Hypothesis Room : forall Q0,Q0<=4*m+11 -> lin3h05_origin.roomAtO true n Q0.
Hypothesis T : rowsR ka M c X mZ hx qx D e2 e C Q=true.
Variables CR QE : nat.
Hypothesis Late : CR<S QE.
Hypothesis EC : Z.of_nat CR=C.
Hypothesis EQ : Z.of_nat QE=Q.
Definition unp (j:nat) : bool := if kindZ hx D j then e j else false.
Theorem given_num : lin3ya7_rest.rowsGiven n m CR QE.
Proof.
 assert (K7:7<=ka) by (clear - K;lia). pose proof T as H. unfold rowsR,numsR in H. rewrite !lazy_and in H. destruct H as ((B & Fr) & (T2 & Cu)).
 pose proof (lin3ya8_z_xt0_ltab.chain_ok n M c m mZ hx qx D C Q EM Qx B) as Ch. pose proof (lin3ya8_z_xt0_ltab.sizes_ok n M c m mZ hx qx D C Q EM Qx B) as Sz.
 pose proof (lin3ya8_z_xt0_ltab.ties_ok n M c m mZ hx qx D C Q EM Qx B) as Ti. pose proof (lin3ya8_z_xt0_ltab.Rect n M c m mZ hx qx D C Q K7 EM Qx B K KM Lf Lim) as Rect.
 pose proof (lin3ya8_z_xt0_ltab.tight_two n M c mZ hx qx D C Q K7 Qx B) as Ti2.
 pose proof (lin3ya8_z_xt0_ltab.dt2_z n M c mZ hx qx D C Q Qx B) as D2. pose proof (proj2 (proj2 Ch)) as CM.
 assert (Two:lin3x17_row.rowRect d2 (lin3h32_rows.W2 ka) (fun u:nat=>@lin3h22_values.amountAt true ka u) (lin3ex6u_y01h_rows.U2 h2x q2) (lin3ex6u_y01h_rows.K2 h2x)) by exact (lin3xg2_rows.rect_twod n M m h2x q2 c Hf qf K Lim Ch Ti2).
 refine (rows_given n M m h2x q2 c Hf qf (dateOf e2 (dt2 h2x q2)) (wordOf e2 d2 amK h2x q2) (fun j=>dateOf (unp j) (dt Hf qf j)) (fun j=>wordOf (unp j) (ds j) (bT j) (Hf j) (qf j)) K KM Lf Lim Room Ch Sz Ti Rect Two
  (fun _=>frontOf e2 q2) (ffR hx D e) _ _ CR QE Late (lin3ya8_z_xt0_ltab.growth_ok n M c m mZ hx qx D C Q EM Qx B CR QE EC EQ) _).
 - destruct e2;cbn [cutOr] in T2.
   + eapply two_due;try eassumption;[reflexivity|reflexivity|]. exact (lin3ya8_z_xt3_lnum.state_ok n K7 true 0 _ _ _ _ _ _ D2 (Z2Nat.id _ (proj1 Qx)) EM T2).
   + assert (Tw:(lin3e227_upper.tollL (lin3e41_tow.dP d2)<=lin3e570_row.rowPrice d2 amK (dt2 h2x q2))%Z /\ lin3ya8_z_xt0_lkind.rowLink d2 amK (lin3e565_seed.thirdDate h2x+q2) (S m) (lin3i38_kept.cutFields d2 amK h2x q2) (fun _=>lin3x12_guard.cutFront q2)).
     { unfold lin3ya8_z_xt0_ltab.cutLT in T2. destruct (cutT1 _ _ _ _ _) eqn:E.
       - eapply lin3ya8_z_xt0_lkind.two_old;try eassumption. exact (lin3ya8_z_xt0_ltab.cut_ok n K7 0 _ _ _ _ D2 EM E).
       - eapply lin3ya8_z_xt0_lkind.two_tall;try eassumption. exact (lin3ya8_z_xt0_ltab.tall_ok n K7 0 _ _ _ _ D2 EM T2). }
     eapply two_kind;try eassumption;[reflexivity|reflexivity|exact (proj1 Tw)|exact (proj2 Tw)].
 - intros j J. pose proof (lin3ya8_z_xt0_ltab.dt_z n M c mZ hx qx D C Q Qx B j J) as W. pose proof (lin3ya8_z_xt0_ltab.mf_z n M c mZ hx qx D C Q Qx B j (Nat.le_le_succ_r _ _ J)) as V. pose proof (proj1 (proj2 Ch) j J) as L.
   unfold ffR. destruct (kindZ hx D j) eqn:E.
   + assert (Lt:(tz D j<mz hx D j)%Z) by (apply Z.ltb_lt;exact E).
     destruct (Nat.le_gt_cases j c) as [A|A].
     2:{ exfalso. destruct j as [|i];[clear - A;lia|]. pose proof (proj1 Ti i ltac:(clear - A J;lia)) as T1. cbn [lin3ex6u_y01h_rows.Mf] in V. clear - T1 W V Lt. lia. }
     pose proof (all_seq _ _ _ Cu j ltac:(clear - A;lia)) as F. cbv beta in F. rewrite E in F. destruct (e j) eqn:Ej;cbn [cutOr] in F.
     * eapply row_due;try eassumption;[cbv beta;unfold unp;rewrite E,Ej;reflexivity|cbv beta;unfold unp;rewrite E,Ej;reflexivity|].
       refine (lin3ya8_z_xt3_lnum.state_ok n K7 true (S j) _ _ _ _ _ _ W (lin3ya8_z_xt0_ltab.qf_z D j) _ F). clear - W V Lt. lia.
     * eapply kind_of;try eassumption;[cbv beta;unfold unp;rewrite E,Ej;reflexivity|cbv beta;unfold unp;rewrite E,Ej;reflexivity|].
       exact (lin3ya8_z_xt0_ltab.any_num n M c m mZ hx qx D C Q K7 EM Qx B K KM Lf Lim j A Lt F).
   + eapply kind_of;try eassumption;[cbv beta;unfold unp;rewrite E;reflexivity|cbv beta;unfold unp;rewrite E;reflexivity|].
     apply (lin3ya8_z_xt0_ltab.tie_num n M c m mZ hx qx D C Q K7 EM Qx B K KM Lf Lim j J). unfold kindZ in E. apply Z.ltb_ge in E. clear - E W V L. lia.
 - intro f0. unfold frontR in Fr. destruct (lin3xg2_free.lastG (ffR hx D e) 0 (S M) (frontOf e2 q2)) eqn:E;solve[reflexivity|discriminate Fr].
Qed.
End Meaning.
(* TABLES *)
Definition tableR (e2:nat->LineLevel->bool) (e:nat->LineLevel->nat->bool) (N:nat) (r:LineLevel) : bool :=
 rowsR (level N) (N-2) (indexC r) (lin3w48_c_y01g_num.scaleZ (level N)) (lM r) (idx (lU r)) (quo (lU r)) (datesZ (N-2) (lCut r)) (e2 N r) (e N r) (startZ r) (endZ r).
Theorem given_kinds e2 e : lin3ya7_rest.tableGiven (tableR e2 e).
Proof.
 intros N r m CR QE K V Lf Lim Room Late EC EQ T.
 exact (given_num N (N-2) (indexC r) m _ _ _ _ _ _ _ _ K V (quo_range (lU r)) ltac:(clear - K;unfold level in *;lia) Lf Lim Room T CR QE Late EC EQ).
Qed.
Definition tableU (U:list nat) : nat->LineLevel->bool := tableR (fun _ _=>lin3xt3_level.dueTwo U) (fun _ r=>lin3xt3_level.dueRow U (indexC r)).
Theorem given_list U : lin3ya7_rest.tableGiven (tableU U).
Proof. exact (given_kinds _ _). Qed.
Theorem given_auto : lin3ya7_rest.tableGiven (onRow rowsA).
Proof. exact (given_kinds (fun N r=>pick2 (level N) (lin3w48_c_y01g_num.scaleZ (level N)) (lM r) (idx (lU r)) (quo (lU r)))
 (fun N r=>pick (level N) (indexC r) (lin3w48_c_y01g_num.scaleZ (level N)) (idx (lU r)) (datesZ (N-2) (lCut r)))). Qed.
Theorem keep_onRow N r : onRow lin3ya8_z_xt0_lrow.rowsL N r=true -> onRow rowsA N r=true.
Proof. exact (keep_tall _ _ _ _ _ _ _ _ _ _). Qed.
End WidthS.
