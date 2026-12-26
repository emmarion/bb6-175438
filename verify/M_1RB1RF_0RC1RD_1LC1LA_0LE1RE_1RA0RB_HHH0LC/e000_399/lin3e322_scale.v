From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cap_up l k r M i b x :
 2<=l -> b*l*x<=1000*vL l k M ->
 1000*muL l^i*vL l k r<=b*l^i*l*x ->
 muL l^i*vL l k r<=l^i*vL l k M.
Proof.
 intros L H B. pose proof (Z.mul_le_mono_nonneg_l _ _ (l^i) (Z.pow_nonneg l i ltac:(lia)) H).
 set (u:=l^i) in *. set (y:=muL l^i) in *. nia.
Qed.
Lemma cap_down l k r M i b x :
 2<=l -> 1000*vL l k M<=b*l*x ->
 b*l^i*l*x<=1000*muL l^i*vL l k r ->
 l^i*vL l k M<=muL l^i*vL l k r.
Proof.
 intros L H B. pose proof (Z.mul_le_mono_nonneg_l _ _ (l^i) (Z.pow_nonneg l i ltac:(lia)) H).
 set (u:=l^i) in *. set (y:=muL l^i) in *. nia.
Qed.
Lemma cap_strict l k r M i b x :
 2<=l -> 0<=i -> 1000*vL l k M<b*l*x ->
 b*l^i*l*x<=1000*muL l^i*vL l k r ->
 l^i*vL l k M<muL l^i*vL l k r.
Proof.
 intros L I0 H B. assert (G:l^i*(1000*vL l k M)<l^i*(b*l*x)) by (apply Z.mul_lt_mono_pos_l;[apply Z.pow_pos_nonneg;lia|exact H]).
 set (u:=l^i) in *. set (y:=muL l^i) in *. nia.
Qed.
