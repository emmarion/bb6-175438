From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel.
Import ListNotations.
From L3 Require Import lin3e707_guard lin3e707_cost lin3e17_val lin3e714_reserve lin3e714_step lin3e714_train lin3e51_sweepv lin3e107_cfold lin3e107_sweep lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition inputPhase r P (f:bool) q :=
 if f then margin r (p4 P) K1 0 q 1 else margin r (p4 P) KE 1 q 1.
Definition outputPhase r P (f:bool) q b :=
 margin r (p4 P) (if f then KE else KV) 1 (q+P+(if f then 4 else 5)) b.
Theorem full_unit r P f q s g y :
 (1<=r)%Z -> 128<=P -> 64<=q -> q+P+2<=limit P ->
 inputPhase r P f q s -> ranged P g -> ranged P y ->
 exists d,vobj s (OA (g::dtsN (S P)) y)=Some d /\ outputPhase r P f q (rN y) d.
Proof.
 intros R L Q C H G (Y & B). pose proof (big_price _ L) as A.
 pose proof (small_cost P _ L C) as M.
 destruct f;unfold inputPhase,outputPhase in *;cbn [vobj].
 - destruct (scale_train _ _ K1 0 q 1 s g R L ltac:(discriminate) Q C H G) as (u & E & D).
   rewrite E. replace (q+P+4) with (2+(q+P+2)) by lia.
   exact (bank_end r _ K1 _ _ _ y KE 1 _ R M A ltac:(lia) ltac:(discriminate) D ltac:(lia) B eq_refl).
 - destruct (scale_train _ _ KE 1 q 1 s g R L ltac:(discriminate) Q C H G) as (u & E & D).
   rewrite E. replace (q+P+5) with (3+(q+P+2)) by lia.
   exact (bank_end r _ KE _ _ _ y KV 1 _ R M A ltac:(lia) ltac:(discriminate) D ltac:(lia) B eq_refl).
Qed.
Lemma full_motion s gs y d :
 vobj s (OA gs y)=Some d ->
 StepOKC s (objsV [OA gs y]) (olen [OA gs y]) d.
Proof.
 intro E. apply sweep_lawC. cbn [vsweepX vobjX]. rewrite E. reflexivity.
Qed.
Lemma lift_input X P (f:bool) q s :
 (0<=X)%Z -> 128<=P -> P+12<=q ->
 (if f then safeFold X K1 0 q 1 s else safeFold X KE 1 q 1 s) ->
 inputPhase 9 P f q s.
Proof.
 intros A L W H.
 pose proof (big_price P L) as U.
 assert (D:(8*(8+1)*(256*p4 P)<=2*p4 q)%Z).
 { assert (V:(4^12*p4 P<=p4 q)%Z).
   { rewrite !p4_eq,<-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia. }
   change (4^12)%Z with 16777216%Z in V. lia. }
 destruct f; exact (lift_reserve 8 X (p4 P) _ _ _ _ _ ltac:(lia) A ltac:(lia) D (margin_start _ _ _ _ _ _ H)).
Qed.
