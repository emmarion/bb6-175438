From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3e267_law lin3e272_lift lin3e302_pure lin3e38_lvl lin3e39_inst lin3e40_x lin3e41_fin lin3e41_tow lin3e532_budget lin3e570_ready lin3e83_law lin3e92_crossz lin3e93_sweep lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h32_rows lin3h36_four lin3h41_four lin3h42_rect lin3h53_three lin3h57_corner lin3i25_band lin3i25_sizes lin3i27_grow lin3i27_rect lin3i31_base lin3i31_cert lin3i31_line lin3i31_slack lin3r_rules.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e532_budget lin3e93_sweep lin3e92_crossz lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e226_space lin3h30_ladder lin3e39_inst lin3e20_zone lin3e223_place lin3e302_pure lin3h17_e546_gate lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3e38_lvl lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e267_law lin3h32_rows lin3h36_four lin3h41_four lin3h42_rect.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3h53_three lin3i25_sizes lin3i25_band lin3i27_grow lin3i27_rect lin3h57_corner lin3i31_cert lin3i31_slack lin3i31_base lin3i31_line.
Local Open Scope Z_scope.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation PL := lin3e38_lvl.PL.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation creditAt := lin3e532_budget.creditAt.
Local Notation liftsAt ka := (lin3e272_lift.frozenLifts (lin3e272_lift.contactWidth ka) (ka+9) 0 (lin3e267_law.target ka 1)).
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Definition dscG (ka i:nat) : ldat := match i with 0%nat => e4 ka 0 | S j => rowG ka j end.
Lemma root_three t U' : (1<=t)%nat -> (76*t<=U')%nat ->
 cfL (lamT 2) (18*t-6) (9*t)*coefAt 4 1<=wt U'.
Proof.
 intros T HU. pose proof (lin3h41_four.lam_low 2) as L4.
 pose proof (p2_cf _ _ (lamT 2) (18*t-6) (9*t) ltac:(lia) p2_lam4 ltac:(lia)) as F.
 pose proof (coef_sharp 4 1 ltac:(lia)) as F2.
 pose proof (under_wt _ _ (2*1) (4*t) 4 _ _ F F2 ltac:(lia)) as Y.
 apply (Z.le_trans _ _ _ Y). apply wt_mono. lia.
Qed.
Theorem three_window ka j : (9<=ka<=17)%nat -> (j<=38)%nat -> certW ka j -> liftsAt ka ->
 rowRect (e4 ka 0) (W4 ka (coefAt 4 1)) (childClock (d3K ka 17 17 0) (am ka 0)) (18*4^(ka-6)-6) (9*4^(ka-6)).
Proof.
 intros K J Cert Lf. pose proof (Nat.pow_nonzero 4 (ka-6) ltac:(lia)) as T.
 apply (three_clock ka 0 (72*4^(ka-6)-6) (36*4^(ka-6)) _ _ (76*4^(ka-6)) K).
 - apply (root_window ka _ K). lia.
 - apply (root_window ka _ K). lia.
 - exact Lf.
 - exact (two_window ka j 17 17 0 K J Cert).
 - lia.
 - lia.
 - lia.
 - apply root_three;lia.
Qed.
Lemma rowP_PL ka a J : rowP (PL ka a) J=PL ka (J+a).
Proof. induction J as [|J IH];[reflexivity|]. cbn [rowP]. rewrite IH. reflexivity. Qed.
Lemma row_size ka j : dP (rowG ka j)=PL ka (S (S (S (S j)))).
Proof. destruct j;reflexivity. Qed.
Local Opaque lin3h22_values.amountAt.
Section Rows.
Variables (n kc jc kk:nat).
Local Notation ka := (level n).
Local Notation d2 := (d3K (level n) kc jc kk).
Local Notation x3 := (childClock (d3K (level n) 17 17 0) (am (level n) 0)).
Local Notation W5 := (factor (dP (e4 (level n) 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 (level n) (coefAt 4 1))).
Local Notation x4 := (childClock (e4 (level n) 0) (x3 0%nat)).
Lemma clock_eq j :
 XT (level n) 2 lin3e40_x.ucf3A (level n+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) x4 j
 =childClock (lowD d2 (dscG ka) (S j)) (lowR n d2 (dscG ka) (S j)).
Proof.
 induction j as [|j IH].
 - reflexivity.
 - cbn [XT]. rewrite IH. reflexivity.
Qed.
Theorem tower_ok j m : (9<=ka<=17)%nat -> (j<=38)%nat -> certW ka j -> liftsAt ka -> (m<=ka-6)%nat ->
 towerOK n d2 (dscG ka) m.
Proof.
 intros K J Cert Lf Hm.
 set (M:=(ka-6)%nat). assert (EM:M=S (M-1)) by (unfold M;lia).
 pose proof (three_window ka j K J Cert Lf) as R3. fold M in R3.
 assert (R3':rowRect (e4 ka 0) (W4 ka (coefAt 4 1)) x3 (UfG (S (M-1)) 0) (KfG (S (M-1)) 0)).
 { unfold UfG,KfG. rewrite Nat.sub_0_r,<-EM. exact R3. }
 assert (RL1:RL ka (4*(19*4^(S (S (M-1))))+24)).
 { apply (root_window ka _ K). rewrite <-EM,Nat.pow_succ_r'. fold M. lia. }
 assert (RL2:RL ka (4*(19*4^(S (S (M-1)))+9)+24)).
 { apply (root_window ka _ K). rewrite <-EM,Nat.pow_succ_r'. fold M. lia. }
 pose proof (tower_rows ka 0 (M-1) (19*4^(S (S (M-1)))) x3 K ltac:(unfold M;lia) (le_n _) RL1 RL2 R3') as TR.
 cbv zeta in TR.
 apply (tower_rects n d2 (dscG ka) m
   (fun i=>match i with 0%nat => W4 ka (coefAt 4 1)
    | S i' => WT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) W5 i' end)
   (UfG M) (KfG M)).
 intros i c E. pose proof (Nat.pow_nonzero 4 c ltac:(lia)) as Pc.
 assert (EP:(4^(M-i)=4^c*4^(M-i-c))%nat) by (rewrite <-Nat.pow_add_r;f_equal;lia).
 pose proof (Nat.pow_nonzero 4 (M-i-c) ltac:(lia)) as Pd.
 assert (SZ:(12*4^c<=UfG M i /\ 6*4^c<=KfG M i)%nat) by (unfold UfG,KfG;rewrite EP;nia).
 destruct i as [|i].
 - split;[reflexivity|]. split;[|exact SZ].
   cbn [lowD lowR]. unfold UfG,KfG. rewrite Nat.sub_0_r. exact R3.
 - split.
   { cbn [dscG]. rewrite row_size. change (Pnx (lin3e223_place.upperP ka)) with (PL ka 2). rewrite rowP_PL. f_equal. lia. }
   split;[|exact SZ].
   destruct (TR i ltac:(lia)) as (R & _). rewrite clock_eq in R.
   replace (UfG M (S i)) with (UfG (M-1) i) by (unfold UfG;f_equal;f_equal;f_equal;lia).
   replace (KfG M (S i)) with (KfG (M-1) i) by (unfold KfG;f_equal;f_equal;lia).
   exact R.
Qed.
Theorem growth_closed j FbN tail res f m0 y (mid:Q*tape) :
 (9<=ka<=17)%nat -> (j<=38)%nat -> certW ka j -> liftsAt ka -> (m0<=ka-6)%nat ->
 creditAt res (exitSize n) f -> irrBand n res -> gapOK n f m0 y ->
 irrGrown n d2 (dscG ka) FbN tail m0 y mid ->
 exists g (dst:Q*tape), mid -[tm]->* dst /\ irrTouched n d2 (dscG ka) FbN tail (ka-6) g dst /\
  (Z.of_nat f-32*p4 (farE (exitSize n) (Pnx (lin3e223_place.upperP ka)) (ka-4))<=Z.of_nat g)%Z /\ (g<=f)%nat.
Proof.
 intros K J Cert Lf Hm Cr Band GO G.
 pose proof (Nat.pow_nonzero 4 (ka-6) ltac:(lia)) as T.
 apply (irr_growth n d2 (W2 ka) (72*4^(ka-6)-6) (36*4^(ka-6)) (dscG ka) FbN tail res f m0 y mid Hm).
 - intros i Hi. split;[|exact (tower_ok j i K J Cert Lf ltac:(lia))].
   apply (line_ok n j kc jc kk _ _ K J Cert).
   pose proof (Nat.pow_nonzero 4 i ltac:(lia)) as Pi.
   assert (EP:(4^(ka-6)=4^i*4^(ka-6-i))%nat) by (rewrite <-Nat.pow_add_r;f_equal;lia).
   assert (Pd:(4<=4^(ka-6-i))%nat).
   { replace (ka-6-i)%nat with (S (ka-7-i)) by lia. rewrite Nat.pow_succ_r'.
     pose proof (Nat.pow_nonzero 4 (ka-7-i) ltac:(lia)). lia. }
   rewrite EP. nia.
 - apply (line_ok n j kc jc kk _ _ K J Cert). lia.
 - exact (tower_ok j _ K J Cert Lf (le_n _)).
 - pose proof (lin3e92_crossz.pK_big ka ltac:(lia)) as B. unfold lin3e83_law.pK in B. lia.
 - exact Cr.
 - exact Band.
 - exact GO.
 - exact G.
Qed.
End Rows.
