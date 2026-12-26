From L3 Require lin3b1_jump lin3e0_fastphi lin3e105_skel lin3e106_cons lin3e107_cfold lin3e107_cons lin3e126_foldz lin3e131_foldw lin3e133_foldv lin3e133_vlife lin3e136_foldv lin3e17_val lin3e233_pass lin3e740_end lin3e740_finish lin3e93_sweep lin3e98_frz0 lin3k_phi lin3r_round lin3s3_vdesc.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e0_fastphi lin3e17_val lin3e105_skel lin3e107_cfold lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e107_cfold lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e136_foldv lin3e131_foldw lin3e107_cfold lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e107_cfold lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
From L3 Require Import lin3e105_skel lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3k_phi lin3e17_val.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b1_jump lin3e0_fastphi lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3e107_cfold lin3e126_foldz lin3e131_foldw lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e653_start.horizonX.
From L3 Require Import lin3e105_skel lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e98_frz0 lin3e740_end lin3s3_vdesc lin3e126_foldz lin3e133_vlife lin3e133_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e106_cons lin3b1_jump lin3e0_fastphi lin3e105_skel lin3e136_foldv lin3e131_foldw lin3e126_foldz lin3e107_cfold lin3e133_foldv lin3e740_finish lin3e740_end lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Lemma train_cells n : tlenN (dtsN n)+4<=3*Lp n+1.
Proof.
 induction n as [|n IH];[cbn;lia|].
 cbn [dtsN tlenN Lp]. rewrite N2Nat.inj_mul,LpF_eq,LpN_eq,Nat2N.id.
 change (N.to_nat 6) with 6. lia.
Qed.
Lemma Lp_p4 n : (3*Z.of_nat (Lp n)+1=p4 (S n))%Z.
Proof.
 induction n as [|n IH].
 - rewrite p4S',p4_eq. cbn. lia.
 - cbn [Lp]. rewrite (p4S' (S n)). lia.
Qed.
Lemma p4_up a b : a<=b -> (p4 a<=p4 b)%Z.
Proof. intro H. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Lemma p4_lin n : (4*Z.of_nat n+40<=p4 (n+3))%Z.
Proof.
 induction n as [|n IH].
 - rewrite p4_eq. cbn. lia.
 - change (S n+3) with (S (n+3)). rewrite p4S'. lia.
Qed.
Lemma p4_lin' P : 3<=P -> (4*Z.of_nat P+28<=p4 P)%Z.
Proof. intro H. pose proof (p4_lin (P-3)) as E. replace (P-3+3) with P in E by lia. lia. Qed.
Lemma pay_Z P : Z.of_nat (finishPay P)=p4 P.
Proof. unfold finishPay. pose proof (p4_up 0 P ltac:(lia)) as E. rewrite (p4_eq 0) in E. cbn in E. lia. Qed.
Lemma train_len P p : p+2<=P -> 3<=P -> (Z.of_nat (ilenV (finalItems P p))<=6*p4 P)%Z.
Proof.
 intros H H3. cbn [finalItems ilenV ilenV1 ilenW1 olenZ1 olen1 lin3e233_pass.lastObj]. rewrite Nat2N.id.
 pose proof (train_cells (S (S p))) as T. pose proof (Lp_p4 (S (S p))) as E.
 pose proof (p4_up (S (S (S p))) (S P) ltac:(lia)) as M. rewrite (p4S' P) in M.
 pose proof (pay_Z P) as Y. pose proof (p4_lin' P H3) as Lin. lia.
Qed.
Lemma plain_len P p : p+2<=P -> 3<=P ->
 (Z.of_nat (length (fzBL (S p) (Nfz (S p)+finishPay P)))<=6*p4 P)%Z.
Proof.
 intros H H3. unfold fzBL. rewrite !length_app,!lin3e107_cons.len_p1,flat_len.
 pose proof (rl_fz (S p)) as R. pose proof (Lp_p4 (S p)) as E.
 pose proof (p4_up (S (S p)) P ltac:(lia)) as M.
 pose proof (pay_Z P) as Y. pose proof (p4_lin' P H3) as Lin. lia.
Qed.
Lemma frozen_len P p Y : Tp :: T1 :: Y=XV (S p) (2*Lp (S p)-1) -> p+2<=P -> 3<=P ->
 (Z.of_nat (length (fzWL (S p) Y (NV (S p)+finishPay P)))<=6*p4 P)%Z.
Proof.
 intros EY H H3. rewrite (fzWL_len (S p) Y ltac:(lia) EY).
 pose proof (Lp_p4 (S p)) as E. pose proof (p4_up (S (S p)) P ltac:(lia)) as M.
 pose proof (pay_Z P) as Z. pose proof (p4_lin' P H3) as Lin. lia.
Qed.
