From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e237_value lin3e238_poly lin3e239_charge lin3e38_sz lin3e38_lvk lin3e42_fast lin3e229_hit lin3e257_div lin3e16_child.
Import ListNotations.
From L3 Require Import lin3e340_fee lin3e340_bounds.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma net_margin a p l e b c x t :
 1000000<=a -> 0<=100*p<=a -> 3*l=4*a-1 -> 200*(a*a)<=e<=1024*(a*a) ->
 0<=b<=x -> 0<=c -> 4*x<=a -> 4*c<=a ->
 15*(t-6)=net a p l e b c x ->
 let f:=1024*(a*a) in f*f+4*f<=t-2<2*(f*f)-4*f.
Proof.
 intros A P L E B C X Y T f.
 pose proof (debt_limits a p b c x A P B C X Y) as H.
 unfold net in T. fold f in T. set (h:=debt a p b c x) in *.
 assert (Z0: 100000<=f /\ 1024*a<=f /\ 30*h<=f /\ 10000*(2*p+6)<=f)
   by (clear - A H P;unfold f;nia).
 assert (W:0<=x + (8*l+11*p+42) - 3 + (128*a*x+e-h)<=2*f) by (clear - A H P E L X B;unfold f;nia).
 assert (U:0<=30*f*h<=f*f) by (clear - Z0 H;nia).
 assert (V:0<=120*(2*p+6)*(f+1)<=f*f) by (clear - Z0 P;nia).
 assert (J:100000*f<=f*f) by (clear - Z0;nia).
 rewrite Z.pow_2_r in T. lia.
Qed.
Definition margin P G :=
 let f:=FF (pc3 P) in
 Z.of_N G mod 4=3 /\ f*f+4*f<=Z.of_N G<2*(f*f)-4*f.
Lemma child_margin P b c x g :
 RegA P -> Z.of_nat P mod 4=0 -> b mod 4=3 -> x mod 4=3 ->
 0<=b<=x -> 0<=c -> 4*x<=4^Z.of_nat P -> 4*c<=4^Z.of_nat P ->
 Z.of_N g=hitCost P b c ->
 margin P (Z.to_N (token P x g)-2)%N.
Proof.
 intros R P4 B4 X4 B C X Y G.
 pose proof (proj1 R) as U. pose proof (proj1 U) as N0.
 pose proof (fee_form P b c x g U G) as V.
 pose proof (fee_mod _ _ _ _ _ _ _ _ P4 (charge_mod P R) B4 X4 V) as M.
 pose proof (net_margin _ _ _ _ _ _ _ _ (lin3e38_sz.A_big P U)
    (conj (Z.mul_nonneg_nonneg 100 (Z.of_nat P) ltac:(lia) (Nat2Z.is_nonneg P)) (lin3e38_lvk.p4_lin P ltac:(lia))) (L_A P U) (charge_limits P U)
    B C X Y V) as T.
 cbv zeta in T. rewrite <- third_ff in T.
 assert (D:0<FF (pc3 P)) by (unfold FF;apply Z.pow_pos_nonneg;lia).
 assert (E:Z.of_N (Z.to_N (token P x g)-2)=token P x g-2) by (clear - T D;nia).
 unfold margin. rewrite E. exact (conj M T).
Qed.
