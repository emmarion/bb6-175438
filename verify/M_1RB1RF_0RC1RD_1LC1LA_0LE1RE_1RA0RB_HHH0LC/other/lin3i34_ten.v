From L3 Require lin3e20_zone lin3e223_place lin3e38_lvl lin3e41_fin lin3e41_tow lin3e42_fast lin3h22_values lin3h30_ladder lin3h32_rows lin3h42_rect lin3h57_corner lin3i25_sizes lin3i31_cert lin3i31_tower lin3i34_line.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e42_fast lin3h30_ladder lin3e20_zone lin3e223_place lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e38_lvl lin3e42_fast.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h32_rows lin3h42_rect lin3h57_corner lin3i31_cert lin3i31_tower lin3i34_line lin3i25_sizes.
Local Open Scope Z_scope.
Local Notation rowRect := lin3h42_rect.rowRect.
Lemma t_big ka : (9<=ka)%nat -> (64<=4^(ka-6))%nat.
Proof.
 intro K. replace (ka-6)%nat with (3+(ka-9))%nat by lia. rewrite Nat.pow_add_r.
 pose proof (Nat.pow_nonzero 4 (ka-9) ltac:(lia)). change (4^3)%nat with 64%nat. lia.
Qed.
Lemma corner_wide t : (1<=t)%nat -> coefAt (208*t+48) (104*t+24)<=wt (210*t+48).
Proof.
 intro T.
 assert (P:P2 0 0 1) by (unfold P2;cbn;lia).
 pose proof (coef_sharp (208*t+48) (104*t+24) ltac:(lia)) as F.
 pose proof (under_wt 0 0 (2*(104*t+24)) (2*t) (208*t+48) 1 _ P F ltac:(lia)) as Y.
 rewrite Z.mul_1_l in Y. apply (Z.le_trans _ _ _ Y). apply wt_mono. lia.
Qed.
Theorem two_wide ka j kc jc kk : (9<=ka<=17)%nat -> (j<=38)%nat -> certW ka j ->
 rowRect (d3K ka kc jc kk) (W2 ka) (fun u=>am ka u) (208*4^(ka-6)+48) (104*4^(ka-6)+24).
Proof.
 intros K J Cert. pose proof (t_big ka ltac:(lia)) as T.
 assert (R:rowRect (d3K ka 17 17 0) (W2 ka) (fun u=>am ka u) (208*4^(ka-6)+48) (104*4^(ka-6)+24)).
 { apply (two_rectJ ka j (848*4^(ka-6)) _ _ (210*4^(ka-6)+48) K J Cert).
   - intros Q HQ. exact (root_wide ka Q K HQ).
   - lia.
   - lia.
   - lia.
   - apply corner_wide. lia. }
 exact R.
Qed.
Local Opaque lin3h22_values.amountAt.
Lemma regA_row ka J : (3<=ka)%nat -> lin3e42_fast.RegA (rowP (Pnx (lin3e223_place.upperP ka)) J).
Proof.
 intro K. change (Pnx (lin3e223_place.upperP ka)) with (lin3e38_lvl.PL ka 2). rewrite rowP_PL.
 exact (lin3e42_fast.regA_PL ka _ K).
Qed.
Lemma dsc_size ka j : dP (dscG ka j)=rowP (Pnx (lin3e223_place.upperP ka)) (S j).
Proof.
 change (Pnx (lin3e223_place.upperP ka)) with (lin3e38_lvl.PL ka 2). rewrite rowP_PL.
 destruct j as [|j];[reflexivity|]. cbn [dscG]. rewrite row_size. f_equal. lia.
Qed.
