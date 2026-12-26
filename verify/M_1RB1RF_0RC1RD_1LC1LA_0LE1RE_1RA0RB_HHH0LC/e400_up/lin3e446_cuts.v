From L3 Require lin3e224_class lin3e257_measured lin3e259_block lin3e27_geo lin3e305_room lin3e324_norm lin3e368_origin lin3e374_dates lin3e38_k2 lin3e39_inst lin3e434_base lin3e445_end lin3e445_loop lin3e446_band lin3e446_gate lin3e446_price lin3e446_rise lin3e446_span.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e224_class lin3e39_inst lin3e305_room lin3e434_base lin3e324_norm lin3e259_block lin3e374_dates lin3e446_band lin3e446_price lin3e446_rise lin3e446_span lin3e445_loop lin3e445_end lin3e257_measured lin3e368_origin lin3e446_gate.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma exp_six Q : exp_at 6 false 24 Q.
Proof. unfold exp_at,largeExp,indexB,waitB,indexAt,waitingAt,pairsAt,origin. lia. Qed.
Lemma read_weight ka irr A Q :
 vL lam2 (kap2K ka) (remB ka irr A Q)=level_weight ka irr A Q.
Proof. unfold level_weight,input_weight,remB. reflexivity. Qed.
Local Opaque input_weight remB vL kap2K.
Lemma anchor : level_weight 6 false 24 800=v800.
Proof. unfold level_weight,v800. reflexivity. Qed.
Lemma last422 : last_cap (lowD 6 3) (remB 6 false 24 800) 422.
Proof.
 apply cap_root;[lia|].
 rewrite read_weight,anchor. exact marker422.
Qed.
Lemma root_kappa ka :
 (kapT ka 0<=row_scale ka 0)%Z -> (kap2K ka<=lam2*sizeR ka)%Z.
Proof. exact (fun H=>H). Qed.
Definition line6 i:=424-18*i.
Local Opaque level_weight lin3e324_price.costR lin3e324_price.capR sizeR v800.
Theorem price6 i : i<=23 -> root_price 6 false 3 24 (800+i) (line6 i).
Proof.
 intro I. set (j:=423-18*i).
 assert (A:j+18*i=423) by (unfold j;lia).
 assert (B:S j+18*i=424) by (unfold j;lia).
 assert (C:line6 i=S j) by (unfold line6,j;lia).
 pose proof (shifted_weights 6 false 24 800 18 23 i j ltac:(lia) ltac:(lia) (exp_six _) drift18 I) as H.
 cbv zeta in H. rewrite anchor,A,B in H. destruct (H marker423 marker424) as [U D].
 rewrite C. exact (root_guard 6 false 3 24 (800+i) j ltac:(clear;lia)
   (root_kappa 6 (proj2 (proj2 (proj2 start_six)))) U D).
Qed.
