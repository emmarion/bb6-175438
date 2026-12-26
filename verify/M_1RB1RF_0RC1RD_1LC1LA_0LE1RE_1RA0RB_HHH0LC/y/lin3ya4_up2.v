(* lin3ya4_up2, by hand (stage lin3ya4): THE CHILD'S ROW STATES AS ROWS OF lin3ya4_list0.
   GoodC k j st : a state lin3xz3_rows.GoodF (old, carrying, or a law with ChildF) and, for a law, its raised reading from FE and F1 (lin3ya4_law0.RaiseC).   good_old : lin3yb8_row.GoodW is GoodC.   conv1 : as a state of lin3xz1_state.
   RowC k j st  : WHAT THE LIST ASKS OF A ROW: the entry's facts, ChildOK, one more visit and ChildUp when it is untied or pays at index >= 2, and a date 0 mod 4 if it carries.
   row_C   : GoodC -> RowC.   short_C : lin3ya4_list0.ShortState -> RowC (date + 1 = deadline).
   carry_C : k >= 9, a carrying row under any other: lin3ya4_list0.CarryC (lin3xz2_num: a tied row above pays; row three is never tied there).
   last_C  : the last front is F1 when the three top rows are of GoodC.
   cross_any : row two carrying: lin3ya4_wide0.cross_wide with "row three takes the visit" (Raises) in place of its fact and date.
   No level cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3ya4_law0 lin3xz3_rows.
From L3 Require lin3e437_six lin3e554_source lin3e716_fields lin3e786_rear lin3f27_link lin3ya4_up1 lin3ya4_list0 lin3yb8_row lin3xz1_state lin3xy4_gate lin3xz1_pass lin3xz2_row lin3xz2_num lin3xy6_rows lin3xw1_row lin3xw3_top lin3xi2_seed lin3e729_inner lin3f27_fold lin3e671_law lin3e668_law lin3e653_start lin3e786_clock lin3ya4_wide0.
From Coq Require Import List Arith Lia ZArith.
From L3 Require Import lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xx7_state lin3ya6_lcover lin3xv6_cover.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation GoodF := lin3xz3_rows.GoodF.
Local Notation GoodW := lin3yb8_row.GoodW.
Local Notation ChildOK := lin3ya4_list0.ChildOK.
Local Notation ChildUp := lin3ya4_list0.ChildUp.
Local Notation cnext := lin3ya4_list0.cnext.
Local Notation wideRow := lin3xy4_gate.wideRow.
Local Opaque lin3e227_upper.tollL lin3e9_unit.AP lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Definition GoodC k j (st:xstate) : Prop := GoodF k j st /\ match st with Law Sl f => lin3ya4_law0.RaiseC k j Sl f | _ => True end.
Definition RowC k j (st:lin3xz1_state.xstate) : Prop := lin3xz1_state.xFact k j st /\ ChildOK k j st /\
 (raisedOK k j -> rU k j<rM k j \/ (2<=j /\ rU k j=rM k j /\ (lin3e227_upper.tollL (dP (rD k j))<=lin3e570_row.rowPrice (rD k j) (rR k j) (rU k j))%Z) -> lin3xz1_pass.Raises k j st /\ ChildUp k j st) /\
 (lin3xz1_state.xCarry st=true -> rU k j mod 4=0).
Definition conv1 k i (st:xstate) : lin3xz1_state.xstate := match st with
 | Old (Reg Carry) => lin3xz1_state.Any true (fun b T=>rowsRuns [rowV k i b Carry] T) (fun _ _=>FE)
 | Old s => lin3xz1_state.Old s
 | Law Sl f => lin3xz1_state.Any false (fun b T=>lin3xx7_law.lawRow k i (lim k i b) Sl T) (fun _ _=>f) end.
Lemma conv1_carry k i st : lin3xz1_state.xCarry (conv1 k i st)=xCarry st.
Proof. destruct st as [[s|]|Sl f];[destruct s| |];reflexivity. Qed.
Lemma conv1_row k i b st T : lin3xz1_state.xrowB k i b (conv1 k i st) T=xrowB k i b st T.
Proof. destruct st as [[s|]|Sl f];[destruct s| |];reflexivity. Qed.
Lemma conv1_next k j b f st : cnext k j b f (conv1 k j st)=lin3xy6_rows.knext k j (if b then FE else f) st.
Proof. destruct st as [[s|]|Sl g];[destruct s| |];reflexivity. Qed.
Lemma good_old k j st : 7<=k -> j+4<=k -> GoodW k j st -> GoodC k j st.
Proof.
 intros K J G. split;[exact (lin3xz3_rows.good_W k j st K J G)|]. destruct st as [s|Sl f];[exact Logic.I|]. destruct G as [(G & Ev & Rd)|(_ & E)];[|discriminate E].
 intro Rs. exact (lin3ya4_up1.up_law k j K J Sl f Ev Rd Rs).
Qed.
Section Rows.
Variable n0 : nat.
Local Notation k := (level (S n0)).
Lemma conv1_fact j st : 7<=k -> j+5<=k -> GoodF k j st -> lin3xz1_state.xFact k j (conv1 k j st).
Proof.
 intros K J G. pose proof (lin3xz3_rows.conv_factF n0 j st K J G) as F.
 destruct st as [[s|]|Sl f];[destruct s| |];first [exact F|exact (lin3xz1_state.old_any _ _ _ _ _ F)].
Qed.
Lemma walked_of j st : lin3ya4_up1.UpLink k j (lin3xy6_rows.knext k j FE st) (xrowB k j true st) -> ChildUp k j (conv1 k j st).
Proof.
 intros U f Nf mg lo hi M1 L64 Lo Hi. rewrite conv1_next. destruct (U f mg lo hi Nf M1 L64 Lo ltac:(lia)) as (mg' & B & L). exists mg'. split;[exact B|].
 exact (lin3yb8_row.link_ext _ _ _ _ _ _ _ _ _ _ _ (fun T=>eq_sym (conv1_row k j true st T)) L).
Qed.
Theorem untied_up j st : 7<=k -> j+5<=k -> GoodC k j st -> raisedOK k j -> rU k j<rM k j -> ChildUp k j (conv1 k j st).
Proof.
 intros K J (G & Rl) Rs Un. apply walked_of. destruct (xCarry st) eqn:Ec.
 - pose proof (lin3xz3_rows.carry_F n0 j st G Ec) as W. rewrite (carry_is _ Ec). exact (lin3ya4_up1.up_wide k j K ltac:(lia) W Rs).
 - destruct st as [s|Sl f];[|exact (Rl Rs)].
   pose proof (lin3xz3_rows.calm_F k j _ G Ec) as (U13 & E & (_ & Gg & Fe & _)). destruct (leans_dec k j) as [L|L].
   + rewrite (kindE_lean k j L) in E,Fe. subst s. exact (lin3ya4_up1.up_lean k j K ltac:(lia) Fe Rs).
   + rewrite (kindE_reg k j L) in E. subst s. pose proof (Gg L) as Gd. pose proof Gd as (_ & F & _).
     destruct (kindOf k j) eqn:Kd;cbn [lin3xy6_rows.knext xrowB erowB].
     -- exact (lin3ya4_up1.up_paid k j K ltac:(lia) Gd Kd Rs).
     -- exfalso. unfold kindOf in Kd. repeat match type of Kd with context[if ?b then _ else _] => destruct b end;discriminate Kd.
     -- exfalso. cbn [Fact] in F. cbv zeta in F. lia.
     -- unfold lin3xw1_row.kidF. rewrite Kd. exact (lin3ya4_up1.up_odd k j K ltac:(lia) ltac:(lia) F Rs).
     -- unfold lin3xw1_row.kidF. rewrite Kd. exact (lin3ya4_up1.up_spent k j K ltac:(lia) F Rs).
     -- cbn [xCarry eCarry] in Ec. discriminate Ec.
Qed.
Theorem row_C j st : 7<=k -> j+5<=k -> GoodC k j st -> RowC k j (conv1 k j st).
Proof.
 intros K J GC. pose proof GC as (G & Rl). pose proof (conv1_fact j st K J G) as F. split;[exact F|]. split;[|split].
 - intros f mg lo hi M1 L64 Lo Hi. rewrite conv1_next.
   destruct (lin3xz3_rows.row_linkF n0 j false st mg f lo hi K ltac:(lia) G ltac:(discriminate) M1 L64 Lo ltac:(lia)) as (mg' & B & L). exists mg'. split;[exact B|].
   exact (lin3yb8_row.link_ext _ _ _ _ _ _ _ _ _ _ _ (fun T=>eq_sym (conv1_row k j false st T)) L).
 - intros Rs [Un|(J2 & Te & Pd)];[split;[intro T;exact (lin3xz1_state.raise_x k j _ T K ltac:(lia) Un F)|exact (untied_up j st K J GC Rs Un)]|].
   assert (E:st=Old (Reg Tie) /\ 13<=rU k j).
   { destruct (xCarry st) eqn:Ec;[exfalso;pose proof (lin3xz3_rows.carry_F n0 j st G Ec) as ((_ & Jm & _) & _);lia|].
     pose proof (lin3xz3_rows.calm_F k j st G Ec) as (U13 & Gx). split;[|exact U13]. destruct st as [s|Sl f];[|exfalso;pose proof (proj1 (proj1 Gx));lia].
     destruct Gx as (E & _). rewrite E. f_equal. exact (tie_reg k j Te). }
   destruct E as (-> & U13). split.
   + intro T. rewrite !conv1_row. apply (lin3xz2_row.tie_visit k j K ltac:(lia) J2 Te). rewrite <-Te. exact Pd.
   + apply walked_of. exact (lin3ya4_up1.up_tied k j K ltac:(lia) J2 Te U13 Pd Rs).
 - intro Ec. rewrite conv1_carry in Ec. exact (proj1 (proj2 (lin3xz3_rows.carry_F n0 j st G Ec))).
Qed.
Theorem short_C j : 7<=k -> j+5<=k -> S (rU k j)=rM k j -> lin3ya4_list0.ShortState k j -> exists st,RowC k j st.
Proof.
 intros K J Ed (st & F & Ok & Up & M4). exists st. split;[exact F|]. split;[exact Ok|]. split;[|exact M4].
 intros Rs _. split;[intro T;exact (lin3xz1_state.raise_x k j st T K ltac:(lia) ltac:(lia) F)|exact (Up Rs)].
Qed.
(* A CARRYING ROW UNDER ANY OTHER *)
Theorem carry_C j sts : 9<=k -> S j+5<=k -> RowC k j (sts j) -> lin3xz1_state.xCarry (sts j)=true -> RowC k (S j) (sts (S j)) -> lin3ya4_list0.CarryC k j sts.
Proof.
 intros K J (F & _ & _ & M4) Ec (_ & _ & Up & _). assert (K7:7<=k) by lia. specialize (M4 Ec). unfold lin3ya4_list0.CarryC. destruct (sts j) as [s|c Bd nx];[discriminate Ec|]. cbn [lin3xz1_state.xCarry] in Ec. subst c.
 destruct F as (Lt & _ & _ & _ & _ & Cy & _). destruct (Cy eq_refl) as (Rs & Nv).
 assert (Q:rU k (S j)<rM k (S j) \/ (2<=S j /\ rU k (S j)=rM k (S j) /\ (lin3e227_upper.tollL (dP (rD k (S j)))<=lin3e570_row.rowPrice (rD k (S j)) (rR k (S j)) (rU k (S j)))%Z)).
 { pose proof (lin3xw3_top.date_le k (S j) K7). destruct (Nat.eq_dec (rU k (S j)) (rM k (S j))) as [E|E];[right|left;lia].
   destruct j as [|j];[exfalso;pose proof (lin3xz2_num.three_free k K M4 Lt);lia|]. split;[lia|]. split;[exact E|]. exact (lin3xz2_num.tie_pays k (S j) K7 ltac:(lia) M4 Lt E). }
 destruct (Up Rs Q) as (Rz & Cu). split;[exact Rz|]. intros b f. exact (Cu _ (Nv b f)).
Qed.
End Rows.
Lemma clast_app k sts : forall a j b len f,exists b1 f1,lin3ya4_list0.clast k sts j b (a+len) f=lin3ya4_list0.clast k sts (j+a) b1 len f1.
Proof.
 induction a as [|a IH];intros j b len f;[exists b,f;rewrite Nat.add_0_r;reflexivity|]. cbn [Nat.add lin3ya4_list0.clast]. destruct (IH (S j) (lin3xz1_state.xCarry (sts j)) len (cnext k j b f (sts j))) as (b1 & f1 & E).
 exists b1,f1. rewrite E. replace (S j+a) with (j+S a) by lia. reflexivity.
Qed.
Theorem last_C k z sts : k=z+7 -> 1<=z -> (forall i,z<=i<3+z -> exists st,GoodF k i st /\ sts i=conv1 k i st) -> (forall i,lin3xz1_state.xCarry (sts i)=true -> i<3+z -> S i<=z) -> topDates k ->
 forall b f,lin3ya4_list0.clast k sts 1 b (2+z) f=F1.
Proof.
 intros Kz Z1 G N Td b f. replace (2+z) with ((z-1)+3) by lia. destruct (clast_app k sts (z-1) 1 b 3 f) as (b1 & f1 & E). rewrite E. clear E. replace (1+(z-1)) with z by lia.
 destruct (G z ltac:(lia)) as (A & GA & EA). destruct (G (S z) ltac:(lia)) as (B & GB & EB). destruct (G (S (S z)) ltac:(lia)) as (D & GD & ED).
 assert (Ca:lin3xz1_state.xCarry (sts z)=false) by (destruct (lin3xz1_state.xCarry (sts z)) eqn:E;[pose proof (N z E ltac:(lia));lia|reflexivity]).
 assert (Cb:lin3xz1_state.xCarry (sts (S z))=false) by (destruct (lin3xz1_state.xCarry (sts (S z))) eqn:E;[pose proof (N (S z) E ltac:(lia));lia|reflexivity]).
 assert (Cd:lin3xz1_state.xCarry (sts (S (S z)))=false) by (destruct (lin3xz1_state.xCarry (sts (S (S z)))) eqn:E;[pose proof (N (S (S z)) E ltac:(lia));lia|reflexivity]).
 cbn [lin3ya4_list0.clast]. rewrite Ca,Cb. rewrite EA,EB,ED in *. rewrite conv1_carry in Ca,Cb,Cd. rewrite !conv1_next.
 pose (s7:=fun i=>if Nat.eqb i z then A else if Nat.eqb i (S z) then B else D).
 assert (Sa:s7 z=A) by (unfold s7;rewrite Nat.eqb_refl;reflexivity). assert (Sb:s7 (S z)=B) by (unfold s7;destruct (Nat.eqb_spec (S z) z);[lia|];rewrite Nat.eqb_refl;reflexivity).
 assert (Sd:s7 (S (S z))=D) by (unfold s7;destruct (Nat.eqb_spec (S (S z)) z);[lia|];destruct (Nat.eqb_spec (S (S z)) (S z));[lia|reflexivity]).
 pose proof (lin3xz3_rows.last_frontX k s7 z z (if b1 then FE else f1) Kz (le_n z)) as L. replace (3+z-z) with 3 in L by lia. cbn [lin3xy6_rows.klast] in L. rewrite Sa,Sb,Sd in L. apply L;[|exact Td].
 intros i I. assert (Q:i=z \/ i=S z \/ i=S (S z)) by lia. destruct Q as [->|[->| ->]];[rewrite Sa;exact (lin3xz3_rows.calm_F k _ _ GA Ca)|rewrite Sb;exact (lin3xz3_rows.calm_F k _ _ GB Cb)|rewrite Sd;exact (lin3xz3_rows.calm_F k _ _ GD Cd)].
Qed.
Theorem cross_any n0 st A c : let n:=S n0 in let k:=level n in 7<=k -> wideRow k 0 -> lin3xz1_pass.Raises k 1 st -> lin3e729_inner.beforeTwo n (lin3xz1_state.xrowB k 1 false st A) c ->
 exists dst,c -[tm]->+ dst /\ lin3xi2_seed.atRootB n (rowsRuns [rowV k 0 false Carry] (lin3xz1_state.xrowB k 1 true st A)) dst.
Proof.
 intros n k K Wd Rz (z0 & Start & Row). set (C:=lin3e671_law.rootDate k). pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 pose proof (proj1 (lin3e668_law.final_bounds k C K F)) as Jj. pose proof (lin3e653_start.computed_second k K) as X.
 pose proof (lin3xy4_gate.visit_wide n 0 K ltac:(lia) Wd (lin3e786_clock.endClock n C c) (lin3xz1_state.xrowB k 1 false st A) (lin3xz1_state.xrowB k 1 true st A) z0 c) as Vis.
 pose proof (proj1 Wd) as (_ & _ & _ & _ & Tl & _). pose proof (Rz A) as Up. fold k in Vis.
 set (m:=lin3e668_law.finalCall C) in *. set (x:=lin3e653_start.horizonX k) in *.
 change (rU k 0) with x in Vis,Tl. change (rM k 0) with (S m) in Vis. change (rD k 0) with (lin3e437_six.secondD k) in Vis,Tl. change (rR k 0) with (lin3e554_source.initialUpper k) in Vis,Tl.
 assert (Begin:lin3e786_clock.endClock n C c (lin3xz1_state.xrowB k 1 false st A) x z0 c).
 { unfold lin3e786_clock.endClock. cbv zeta. fold m. rewrite (proj2 (Nat.leb_le _ _) Jj). split;[apply evstep_refl|exact Start]. }
 destruct (Vis (lin3e786_clock.end_flexible _ _ _) (lin3e786_clock.end_walking n C c K F) Up Begin Row) as (dst & _ & Out).
 unfold lin3e786_clock.endClock in Out. cbv zeta in Out. fold m in Out. rewrite (proj2 (Nat.leb_gt (S m) m) ltac:(lia)) in Out. destruct Out as (Run & At).
 exists dst. split;[exact Run|]. split;[exact At|]. split;[|exact Logic.I].
 exact (eq_ind_r (fun T=>lin3e716_fields.secondRear k C T) (lin3e786_rear.low_rear k C _ K F Tl) (lin3ya4_wide0.law_carry k 0 Wd false _)).
Qed.
