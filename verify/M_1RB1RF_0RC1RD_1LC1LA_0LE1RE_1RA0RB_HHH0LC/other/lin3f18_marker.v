From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e318_three lin3e697_mass lin3e659_bound lin3e653_find lin3e664_prefix lin3e699_pin lin3e715_top lin3e27_geo lin3e38_k2 lin3e41_tow lin3e83_law lin3e223_place lin3e257_measured lin3e309_factors lin3e504_hist lin3e547_product lin3e555_order lin3e573_order lin3e669_origin lin3e9_unit lin3e715_compare lin3e787_stop lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Transparent base_power pK root_power.
Lemma four_cap X Y R t V :
 0<X -> 0<R -> 0<t ->
 5*256*1021*(Y*(lam2*t))<X ->
 V*X<=3*2^106*Y*R -> t*V<=3*10^15*R.
Proof.
 intros P Q T A B. unfold lam2 in *.
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ P)).
 rewrite <- (Z.mul_assoc t).
 refine (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ T) B) _).
 replace (t*(3*2^106*Y*R)) with ((3*2^106*(Y*t))*R) by ring.
 replace (3*10^15*R*X) with (3*10^15*X*R) by ring.
 apply Z.mul_le_mono_nonneg_r;[lia|]. nia.
Qed.
Lemma four_lower k q :
 chooseStop k q=CrossFour -> 5*256*1021*measured k q<2^pK k.
Proof.
 unfold chooseStop. cbv zeta.
 repeat match goal with |- context[if ?b then _ else _] => destruct b eqn:? end;
  try discriminate. intros _.
 match goal with H:(_ <=? 5*256*1021*_)=false |- _ => apply Z.leb_gt in H;exact H end.
Qed.
Theorem four_band k q :
 (7<=k)%nat -> chooseStop k q=CrossFour ->
 lam2^Z.of_nat (S q)*startMass k<=3*10^15*root_power k.
Proof.
 intros K H. apply four_lower in H.
 assert (P:0<base_power k) by (unfold base_power,pK;apply Z.pow_pos_nonneg;lia).
 assert (Q:0<root_power k) by (unfold root_power;apply Z.pow_pos_nonneg;lia).
 assert (T:0<lam2^Z.of_nat (S q)) by (apply Z.pow_pos_nonneg;unfold lam2;lia).
 unfold measured in H.
 replace (Z.of_nat (q+2)) with (Z.succ (Z.of_nat (S q))) in H by lia.
 rewrite Z.pow_succ_r in H by lia.
 exact (four_cap _ _ _ _ _ P Q T H (start_ceiling k ltac:(lia))).
Qed.
Theorem four_bracket k q :
 (7<=k)%nat -> chooseStop k q=CrossFour ->
 gainAt lam2 q 0*startMass k<=vL lam2 (kap2K k) (AP (upperP k)).
Proof.
 intros K H. pose proof (four_band k q K H) as B. pose proof (limit_floor k K) as D.
 assert (R:0<=root_power k) by (unfold root_power;apply Z.pow_nonneg;lia).
 unfold gainAt. rewrite Nat.sub_0_r. change (muL lam2^Z.of_nat 0) with 1. rewrite Z.mul_1_l.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in B by lia.
 rewrite <-Z.mul_assoc in B.
 generalize dependent (lam2^Z.of_nat q*startMass k). intros x B.
 generalize dependent (vL lam2 (kap2K k) (AP (upperP k))). intros y D.
 generalize dependent (root_power k). intros w R B D.
 unfold lam2 in *. lia.
Qed.
Local Open Scope nat_scope.
Lemma zero_under d r q :
 viable d r -> rapid d -> 2<=q ->
 (gainAt (dlam d) q 0*capital d r<=capital d (AP (dP d)))%Z ->
 0<wideMarker d r q.
Proof.
 intros V A Q B. destruct V as (D & _ & X & _).
 rewrite <-mass_mark in B by (exact D||lia).
 assert (M:(valueAt d r q 0<=AP (dP d))%Z).
 { destruct A as (L & _). unfold capital,vL in B. nia. }
 destruct (boundary_spec (fun i=>(valueAt d r q i<=?AP (dP d))%Z) (q/2)) as (_ & J & _).
 fold (wideMarker d r q) in J.
 assert (1<=q/2) by (apply Nat.div_le_lower_bound;lia).
 destruct (wideMarker d r q) as [|w] eqn:W;[|lia].
 destruct J as [J|J];[lia|]. apply Z.leb_gt in J. lia.
Qed.
Theorem last_marker k q :
 let d:=lowD k 3 in let r:=due k 0 in
 7<=k -> lastTurn k=q -> chooseStop k q=CrossFour -> 0<wideMarker d r q.
Proof.
 intros d r K E H.
 pose proof (proj1 (turn_spec k K)) as T. rewrite E in T.
 pose proof (room_past k _ K (root_date k K)) as Rm.
 destruct (bottom_ready k K) as [V A].
 pose proof (four_bracket k q K H) as B. rewrite initial_eq in B.
 exact (zero_under d r q V A ltac:(lia) B).
Qed.
