From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e259_block lin3e224_class lin3e83_law lin3e134_tok lin3e221_blocks lin3e221_full lin3e92_inv lin3e308_gate lin3e308_factor lin3e308_test lin3e446_rise lin3e374_dates lin3e447_bits lin3e368_origin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition second_limit ka i t :=
 mergeOK ka i t /\ enables ka (i+2) (S t) /\ ~mergeOK ka (i+2) (S t) /\
 tokJ ka (i+4) (2+S t)<=14 /\ ~enables ka (i+4) (S t).
Lemma second_gate ka i t :
 (3<=ka)%nat -> largeExp ka i t ->
 let m:=amount ka i t in let a:=2^pK ka in
 160*m<a -> a<=160*1021*m -> 5*1021*m<a -> 4*a<=15*256*1021*m ->
 second_limit ka i t.
Proof.
 intros K E m a H X Y Z0.
 pose proof (four_valid _ _ _ E) as V.
 destruct (four_amounts _ _ _ K E) as (A & B & _).
 pose proof (V (i+2)%nat (S t) ltac:(lia)) as F.
 pose proof (V (i+4)%nat (S t) ltac:(lia)) as G.
 unfold second_limit. rewrite !merge_amount by (try exact K;apply V;lia).
 unfold enables. rewrite (cross_Y ka K (i+2) (2+S t) ltac:(lia) (valOKh_exp _ K _ _ F)).
 rewrite (cross_Y ka K (i+4) (2+S t) ltac:(lia) (valOKh_exp _ K _ _ G)).
 rewrite (full_Y ka K (i+4) (2+S t) ltac:(lia) (valOKh_exp _ K _ _ G)).
 fold (amount ka (i+2) (S t)) (amount ka (i+4) (S t)). rewrite A,B.
 split;[exact H|]. split;[split;[exact (valOKh_valOK _ K _ _ F)|lia]|].
 split;[lia|]. split;[lia|]. intros [_ U]. lia.
Qed.
Lemma second_interval ka irr A Q :
 (3<=ka)%nat -> exp_at ka irr A Q ->
 let m:=level_meter ka irr A Q in
 16384*m<=2^pK ka<=32768*m ->
 second_limit ka (indexB irr A Q) (waitB irr A Q).
Proof.
 intros K E m H.
 assert (P:0<2^pK ka) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 unfold m,level_meter in H. apply (second_gate ka _ _ K E);lia.
Qed.
Lemma at825 : second_limit 6 (indexB false 24 825) (waitB false 24 825).
Proof.
 refine (second_interval 6 false 24 825 ltac:(lia) _ range825).
 unfold exp_at,largeExp,indexB,waitB,indexAt,waitingAt,pairsAt,origin. lia.
Qed.
