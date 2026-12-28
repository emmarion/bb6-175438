From L3 Require Import b2_to_d1_level2 e50_to_e54_e3end e52_to_e52_e2 e74_to_e96_ind e84_to_e734_frozen.
(* lin3z10_open4: all of the run that is evaluated: from the blank tape to the opening of level 4. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3z08_st lin3z08_l3.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_round lin3r_rules lin3b1_jump.
Import lin3r_round lin3r_rules lin3b1_jump lin3e50_sweep lin3e52_e2 lin3e84_seq lin3e96_ind.
From Coq Require Import List NArith.
Import ListNotations.
Lemma nat63084 : 63084%nat=N.to_nat 63084. Proof. vm_cast_no_check (eq_refl (N.to_nat 63084)). Qed.
Lemma sweep_form P s n K : pinchK 0=K -> swCfg 0 (SwO P s n)=rden (FVO P,s,n) (ls 0inf (map N.to_nat K ++ lin3d24_leftend.KA)) 0inf.
Proof. intros <-. reflexivity. Qed.
Lemma open4_form : swCfg 0 (SwO (N.to_nat 63084) e2_s e2_n)=rden e2_st (ls 0inf (map N.to_nat e2_K ++ lin3d24_leftend.KA)) 0inf.
Proof. rewrite (sweep_form _ _ _ _ lin3e84_i2.K2_eq). unfold e2_st. rewrite nat63084. reflexivity. Qed.
Theorem blank_open4 : c0 -[tm]->* swCfg 0 (SwO (N.to_nat 63084) e2_s e2_n).
Proof. rewrite open4_form. exact (evstep_trans _ _ _ _ lin3z08_st.blank_start3 (progress_evstep _ _ _ lin3z08_l3.l3_sweep_end0)). Qed.
Print Assumptions blank_open4.
