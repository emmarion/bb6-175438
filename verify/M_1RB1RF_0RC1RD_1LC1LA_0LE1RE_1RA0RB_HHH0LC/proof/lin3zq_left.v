From L3 Require Import b2_to_e25_far2 b2_to_r6_sym d0_to_e12_ret e19_to_e21_chk e36_to_e78_old e55_to_e63_step e72_to_e76_stop e74_to_e196_spill
 e74_to_e78_seq e79_to_e455_front z04_to_z09_start.
(* The chunks at the left of level 4 that a run has not eaten yet, as the engine writes them, are the chunks of the laws. *)
From L3 Require lin3e368_origin.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e35_kap lin3e81_rec lin3e36_res lin3e76_res lin3z04_num4 lin3z04_link.
Import lin3e35_kap lin3b2_rle lin3s3_ret lin3e21_res lin3e79_eng lin3e81_le lin3e81_gen lin3e81_rec lin3e63_step lin3e79_x3 lin3e78_seq lin3e21_pass
 lin3e36_res lin3e16_res lin3e76_res lin3e96_ind lin3e72_ind lin3e137_cnt lin3z04_start4 lin3z04_lean lin3z04_num4 lin3z04_link lin3z09_start.
From Coq Require Import List Arith NArith ZArith Bool Lia.
Import ListNotations.
Local Open Scope N_scope.
(* the last m chunks of level 4 as runs *)
Definition endRuns4 (m : nat) : list run := chunksY d_P d_cn d_s d_d (Nat.iter (d_cnt - m) (fun g => 16 * g + d_d) d_g) m d_L.
Definition Fb4 : N := Fb1G 2 lv4c.
Lemma iter_gk d G k : Nat.iter k (fun g => 16*g+d) G=lin3e21_res.gk d G k.
Proof. induction k as [|k IH];[reflexivity|]. cbn [Nat.iter lin3e21_res.gk]. rewrite <-IH. reflexivity. Qed.
Lemma lres_gen l : l=seqL 1 -> Lres 1 (Fb1G 2 l)=LE l (FbsG 2 l).
Proof. intros ->. unfold Lres. cbn [Nat.even]. unfold FbStop,FbsG. reflexivity. Qed.
Lemma last_gen l : l=seqL 1 -> den (LErunsL l (FbsG 2 l) (debG l)) 0inf=LE l (FbsG 2 l).
Proof.
 intros ->. rewrite LErunsL_eq. pose proof (LEseq_den 1) as B. rewrite <-(LEseqG_eq 1) in B. unfold LEseqG in B. rewrite B.
 unfold FbsL1,FbsG,Fb1G,Fb1L. reflexivity.
Qed.
Lemma last4 : den d_L 0inf=Lres 1 Fb4.
Proof. exact (eq_trans (f_equal (fun z => den z 0inf) (eq_sym n_L)) (eq_trans (last_gen lv4c lv4c_eq) (eq_sym (lres_gen lv4c lv4c_eq)))). Qed.
Lemma right_runs m a : (a+m)%nat=d_cnt -> den (endRuns4 m) 0inf=resN (Lres 1 Fb4) (map (lin3e78_old.chk 4) (seq a m)).
Proof.
 intro E. unfold endRuns4. replace (d_cnt-m)%nat with a by lia.
 rewrite iter_gk,chunksY_eq,chunksG_eq,<-n_P,<-n_cn,<-n_s,<-n_d,<-n_g,chunksL_eq,chunksRuns_den,last4. reflexivity.
Qed.
Theorem rest_runs h : (2*h<=487)%nat -> den (endRuns4 (487-2*h)) 0inf=lin3e368_origin.restAt 4 false (cntA 1 false) h (Lres 1 Fb4).
Proof.
 intro H. unfold lin3e368_origin.restAt.
 assert (N:cntA 1 false=487%nat) by (pose proof cntF_vals as (Q & _);change (cntA 1 false) with (cntF 1);lia).
 rewrite N. assert (D:d_cnt=487%nat) by (unfold d_cnt;lia).
 replace (lin3e368_origin.firstIndex false h) with (2*h)%nat by (unfold lin3e368_origin.firstIndex,lin3e368_origin.origin;lia).
 apply right_runs. rewrite D. lia.
Qed.
