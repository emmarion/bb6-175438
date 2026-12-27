From L3 Require Import e110_to_h08_path e184_to_e227_upper e20_to_ex5_tie e232_to_e493_land e259_to_i38_budget e448_to_f23_slots e499_to_e512_hit
 e674_to_i47_put e678_to_e716_rear e679_to_e695_base e697_to_h22_four e714_to_x04_gap.
From BusyCoq Require TM.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3e41_tow.
Import lin3r_rules lin3e41_tow lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e573_order lin3e659_bound lin3e671_law lin3e714_train
 lin3e715_saved lin3e716_rear lin3e718_object lin3e594_prefix lin3e716_iter lin3e695_drop lin3e695_base lin3e718_paid.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt wideMarker.
Lemma previous_valid k u :
 let d:=lowD k 3 in let r:=due k 0 in
 6<=k -> validMarks k (S u) (wideMarker d r u).
Proof. intros d r K. exact (saved_gaps k u K). Qed.
