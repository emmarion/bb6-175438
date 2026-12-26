From L3 Require lin3e221_loop lin3e267_class lin3e267_law lin3e270_range lin3e272_lift lin3e302_pure lin3e39_inst lin3e39_ncfz lin3e40_x lin3e41_fin lin3e41_tow lin3e570_ready lin3e581_range lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h36_four lin3h41_class lin3h41_four lin3h42_rect lin3h50_bridge lin3h53_three lin3h57_corner lin3i27_grow lin3i27_rect lin3i31_base lin3i31_cert lin3i31_slack lin3i31_tower lin3i33_ten lin3i34_line lin3i34_ten lin3i35_chain.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e39_inst lin3e302_pure lin3h17_e546_gate lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3e39_ncfz lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e581_range lin3e267_class lin3e267_law lin3e270_range lin3h41_class lin3h36_four lin3h41_four lin3h42_rect.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3i27_grow lin3i27_rect lin3h57_corner lin3h53_three lin3i31_cert lin3i31_slack lin3i31_base lin3i31_tower lin3i34_line lin3i34_ten lin3i33_ten lin3i35_chain.
Local Open Scope Z_scope.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation liftsAt ka := (lin3e272_lift.frozenLifts (lin3e272_lift.contactWidth ka) (ka+9) 0 (lin3e267_law.target ka 1)).
Lemma root_threeN t U' : (1<=t)%nat -> (210*t<=U')%nat ->
 cfL (lamT 2) (52*t-4) (26*t-2)*coefAt 4 1<=wt U'.
Proof.
 intros T HU. pose proof (lin3h41_four.lam_low 2) as L4.
 pose proof (p2_cf _ _ (lamT 2) (52*t-4) (26*t-2) ltac:(lia) p2_lam4 ltac:(lia)) as F.
 pose proof (coef_sharp 4 1 ltac:(lia)) as F2.
 pose proof (under_wt _ _ (2*1) (2*t) 4 _ _ F F2 ltac:(lia)) as Y.
 apply (Z.le_trans _ _ _ Y). apply wt_mono. lia.
Qed.
Theorem three_exact ka j : (9<=ka<=17)%nat -> (j<=38)%nat -> certW ka j -> liftsAt ka ->
 rowRect (e4 ka 0) (W4 ka (coefAt 4 1)) (childClock (d3K ka 17 17 0) (am ka 0)) (52*4^(ka-6)-4) (26*4^(ka-6)-2).
Proof.
 intros K J Cert Lf. pose proof (t_big ka ltac:(lia)) as T.
 apply (three_clock ka 0 (208*4^(ka-6)+48) (104*4^(ka-6)+24) _ _ (210*4^(ka-6)) K).
 - apply (root_wide ka _ K). lia.
 - apply (root_wide ka _ K). lia.
 - exact Lf.
 - exact (two_wide ka j 17 17 0 K J Cert).
 - lia.
 - lia.
 - lia.
 - apply root_threeN;lia.
Qed.
Lemma dsc_chain ka i : (9<=ka<=17)%nat -> (i<=30)%nat -> lin3e41_tow.ChD (dscG ka i) (dscG ka (S i)).
Proof.
 intros K Hi. destruct i as [|i].
 - exact (lin3e267_class.ch45_K ka (ka+9) (S (ka+9)) 0 0 0 0 ltac:(lia)).
 - cbn [dscG].
   destruct (row_shape ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) i) as (c & h & a & b & w & E).
   rewrite E.
   destruct (lin3h41_class.upper_widths ka (S (2+i)) ltac:(lia) ltac:(lia)) as (Wa & _). unfold childH in Wa.
   exact (lin3e267_class.next_descriptor ka (2+i) c h a b w ucb3 (lin3e270_range.span ka (S (2+i))) 0 0 0 ltac:(lia) ltac:(lia)).
Qed.
Local Opaque lin3h22_values.amountAt.
Section Rows.
Variables (n kc jc kk:nat).
Local Notation ka := (level n).
Local Notation d2 := (d3K ka kc jc kk).
Local Notation x3 := (childClock (d3K (level n) 17 17 0) (am (level n) 0)).
Local Notation W5 := (factor (dP (e4 (level n) 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 (level n) (coefAt 4 1))).
Local Notation WG := (WT (level n) 2 lin3e40_x.ucf3A (level n+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) W5).
Theorem tower_ten j : (9<=ka<=17)%nat -> (j<=38)%nat -> certW ka j -> liftsAt ka ->
 towerTen n d2 (dscG ka) (ka-6) 10 (WG (ka-6)%nat) 9 4.
Proof.
 intros K J Cert Lf. pose proof (t_big ka ltac:(lia)) as T.
 pose proof (three_exact ka j K J Cert Lf) as R3.
 set (M:=(ka-6)%nat) in *.
 pose proof (lin_pow M) as PM.
 assert (RL1:RL ka (4*(211*4^M)+24)) by (apply (root_wide ka _ K);fold M;lia).
 assert (RL2:RL ka (4*(211*4^M+9)+24)) by (apply (root_wide ka _ K);fold M;lia).
 pose proof (tower_exact ka 0 M (3*4^M) (211*4^M) x3 K ltac:(unfold M;lia)
   ltac:(rewrite !Nat.pow_succ_r';lia) ltac:(rewrite !Nat.pow_succ_r';lia) RL1 RL2 R3) as TR.
 cbv zeta in TR.
 assert (R0:rowRect (dscG ka 0) (W4 ka (coefAt 4 1))
   (childClock (lowD d2 (dscG ka) 0) (lowR n d2 (dscG ka) 0)) (52*4^M-4) (26*4^M-2)).
 { cbn [lowD lowR]. exact R3. }
 assert (RS:forall i, (i<=M)%nat -> rowRect (dscG ka (S i)) (WG i)
   (childClock (lowD d2 (dscG ka) (S i)) (lowR n d2 (dscG ka) (S i))) (UfN M i) (KfN M i)).
 { intros i Hi. destruct (TR i Hi) as (R & _). rewrite (clock_eq n kc jc kk i) in R. exact R. }
 clear TR R3 RL1 RL2.
 unfold towerTen.
 split;[intros i _;exact (dsc_size ka i)|]. split;[|split].
 - intros i Hi. split;[rewrite dsc_size;exact (regA_row ka _ ltac:(lia))|]. split.
   + intros t Ht. rewrite (baseT_low n d2 (dscG ka) i).
     destruct i as [|i].
     * rewrite Nat.sub_0_r in Ht.
       exact (lin3h50_bridge.rect_paid _ _ _ _ _ R0 t ltac:(lia) ltac:(lia)).
     * pose proof (pow4_one (M-S i)) as Pc.
       assert (E2:(4^(M-i)=4*4^(M-S i))%nat) by (replace (M-i)%nat with (S (M-S i)) by lia;apply Nat.pow_succ_r').
       exact (lin3h50_bridge.rect_paid _ _ _ _ _ (RS i ltac:(lia)) t ltac:(unfold UfN;rewrite E2;lia) ltac:(unfold KfN;rewrite E2;lia)).
   + intros u _. cbn [baseT].
     exact (clock_link (dscG ka i) (dscG ka (S i)) _ u (dsc_chain ka i K ltac:(lia))).
 - intros u _. cbn [baseT].
   exact (clock_link d2 (dscG ka 0) _ u (ch34_K ka kc jc kk (ka+9) (S (ka+9)) 0 ltac:(lia))).
 - pose proof (RS M (le_n _)) as R. cbn [lowD lowR] in R.
   replace (UfN M M) with 9%nat in R by (unfold UfN;rewrite Nat.sub_diag;reflexivity).
   replace (KfN M M) with 4%nat in R by (unfold KfN;rewrite Nat.sub_diag;reflexivity).
   exact (conj R (conj (le_n 9) (le_n 4))).
Qed.
End Rows.
