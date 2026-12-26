From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3e302_pure lin3e38_lvl lin3e39_inst lin3e40_x lin3e41_fin lin3e41_tow lin3e532_budget lin3e570_ready lin3ex6_open lin3ex6u_c_i27_grow lin3ex6u_c_x03_v_h53_three lin3ex6u_c_x03_v_i31_line lin3ex6u_c_x06_w_i31_base lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h36_four lin3i27_grow lin3i27_rect lin3i31_slack lin3i31_tower lin3x03_pay lin3x17_row lin3x21_open.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e532_budget lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e226_space lin3h30_ladder lin3e39_inst lin3e20_zone lin3e223_place lin3e302_pure lin3h17_e546_gate lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3e38_lvl lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h36_four.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3i27_grow lin3i27_rect lin3i31_slack.
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation PL := lin3e38_lvl.PL.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation creditAt := lin3e532_budget.creditAt.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
From L3 Require Import lin3i31_tower.
Local Notation matureLine := lin3x03_pay.anyLevel.
Theorem three_window ka j : (9<=ka<=ka)%nat -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert ka j -> liftsAt ka ->
 rowRect (e4 ka 0) (W4 ka (coefAt 4 1)) (childClock (d3K ka 17 17 0) (am ka 0)) (18*4^(ka-6)-6) (9*4^(ka-6)).
Proof.
 intros K J Cert Lf. pose proof (Nat.pow_nonzero 4 (ka-6) ltac:(lia)) as T.
 apply (lin3ex6u_c_x03_v_h53_three.three_clock ka 0 (72*4^(ka-6)-6) (36*4^(ka-6)) _ _ (76*4^(ka-6)) K).
 - apply (lin3ex6u_c_x03_v_i31_line.root_window ka _ K). lia.
 - apply (lin3ex6u_c_x03_v_i31_line.root_window ka _ K). lia.
 - exact Lf.
 - exact (lin3ex6u_c_x03_v_i31_line.two_window ka j 17 17 0 K J Cert).
 - lia.
 - lia.
 - lia.
 - apply root_three;lia.
Qed.
Local Opaque lin3h22_values.amountAt.
Section Rows.
Variables (n kc jc kk:nat).
Local Notation clock_eq := (lin3i31_tower.clock_eq n kc jc kk).
Local Notation growth_closed := (lin3i31_tower.growth_closed n kc jc kk).
Local Notation ka := (level n).
Local Notation d2 := (d3K (level n) kc jc kk).
Local Notation x3 := (childClock (d3K (level n) 17 17 0) (am (level n) 0)).
Local Notation W5 := (factor (dP (e4 (level n) 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 (level n) (coefAt 4 1))).
Local Notation x4 := (childClock (e4 (level n) 0) (x3 0%nat)).
Theorem tower_ok j m : (9<=ka<=ka)%nat -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert ka j -> liftsAt ka -> (m<=ka-6)%nat ->
 lin3ex6u_c_i27_grow.towerOK n d2 (dscG ka) m.
Proof.
 intros K J Cert Lf Hm.
 set (M:=(ka-6)%nat). assert (EM:M=S (M-1)) by (unfold M;lia).
 pose proof (three_window ka j K J Cert Lf) as R3. fold M in R3.
 assert (R3':rowRect (e4 ka 0) (W4 ka (coefAt 4 1)) x3 (UfG (S (M-1)) 0) (KfG (S (M-1)) 0)).
 { unfold UfG,KfG. rewrite Nat.sub_0_r,<-EM. exact R3. }
 assert (RL1:RL ka (4*(19*4^(S (S (M-1))))+24)).
 { apply (lin3ex6u_c_x03_v_i31_line.root_window ka _ K). rewrite <-EM,Nat.pow_succ_r'. fold M. lia. }
 assert (RL2:RL ka (4*(19*4^(S (S (M-1)))+9)+24)).
 { apply (lin3ex6u_c_x03_v_i31_line.root_window ka _ K). rewrite <-EM,Nat.pow_succ_r'. fold M. lia. }
 pose proof (lin3ex6u_c_x06_w_i31_base.tower_rows ka 0 (M-1) (19*4^(S (S (M-1)))) x3 K ltac:(unfold M;lia) (le_n _) RL1 RL2 R3') as TR.
 cbv zeta in TR.
 apply (lin3ex6u_c_i27_grow.tower_rects n d2 (dscG ka) m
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
End Rows.
