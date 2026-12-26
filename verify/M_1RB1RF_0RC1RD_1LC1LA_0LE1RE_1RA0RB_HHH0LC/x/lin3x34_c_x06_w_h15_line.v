From L3 Require lin3x03_u_e525_plan lin3x34_c_x06_base.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e505_clock lin3h15_e505_step lin3h15_e525_depth lin3h15_e525_plan.
Theorem origin_bills ka Q q v z w z' :
 6<=ka<=166 -> 40+16*(Q+q)<=12*ka -> ordinary Q v -> @fundsAt true ka Q v ->
 @calls true ka Q q v z w z' ->
 @bills true ka Q q (@line true ka Q v z) (@line true ka (Q+q) w z') /\
 ordinary (Q+q) w /\ @fundsAt true ka (Q+q) w.
Proof. intros K. exact (@lin3x03_u_e525_plan.generated_bills true ka Q q v z w z' ltac:(lia) (lin3x34_c_x06_base.mature_origin ka ltac:(lia))). Qed.
