From BusyCoq Require TM.
From L3 Require lin3e53_e3 lin3z08_l3 lin3z08_st.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3d24_leftend.
From L3 Require Import lin3e50_sweep lin3e53_e3.
From L3 Require Import lin3r_rules lin3b1_jump lin3s14_ltape lin3e81_i4 lin3e81_inst lin3e87_run4  lin3z04_link lin3z09_eng lin3z09_script4 lin3z09_run.
From Coq Require Import List Arith NArith Bool.
Import ListNotations.
Local Notation E3st := (rden lin3e53_e3.e3_st (ls (ls 0inf (map N.to_nat lin3e53_e3.e3_K ++ lin3d24_leftend.KA)) (lin3e53_e3.e3_Kp ++ [O; N.to_nat lin3e53_e3.e3_np])) 0inf).
Lemma x4_x4e : sdenL (x4 far4X far4Z) -[tm]->* sdenL x4e.
Proof. rewrite x4_num, <- x4s_eq. exact (runY_ok sc4 x4s). Time Qed.
Lemma x4_E3 : sdenL (x4 far4X far4Z) -[tm]->* E3st.
Proof.
  exact (eq_ind (sdenL x4e) (fun c => sdenL (x4 far4X far4Z) -[tm]->* c) x4_x4e _
    (viewE4_ok x4e (FVE lin3e53_e3.e3_P) lin3e53_e3.e3_s lin3e53_e3.e3_n lin3e53_e3.e3_Kp lin3e53_e3.e3_np lin3e53_e3.e3_K x4e_view)).
Time Qed.
Theorem blank_E3 : c0 -[tm]->* E3st.
Proof.
  exact (evstep_trans _ _ _ _ lin3z08_st.blank_start3 (evstep_trans _ _ _ _ (progress_evstep _ _ _ lin3z08_l3.l3_sweep_end0)
    (evstep_trans _ _ _ _ (progress_evstep _ _ _ e2_x4) x4_E3))).
Time Qed.

