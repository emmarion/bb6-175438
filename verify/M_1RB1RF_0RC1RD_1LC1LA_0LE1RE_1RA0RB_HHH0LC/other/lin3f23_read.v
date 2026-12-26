From L3 Require lin3b1_jump lin3e105_skel lin3e107_skel lin3e111_marg lin3e123_tg lin3e131_foldw lin3e136_foldv lin3e20_zone lin3e35_hcr lin3e51_wakef lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e731_render lin3e93_sweep lin3f10_guard lin3f14_frozen.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e20_zone lin3e35_hcr lin3e51_wakef lin3e105_skel lin3e107_skel lin3e111_marg lin3e123_tg lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
From L3 Require Import lin3e131_foldw lin3e136_foldv lin3e731_render lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque vfrzW frz1F.
From L3 Require Import lin3e136_foldv lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque p4 vtrain BQ.
Local Transparent vtrain.
From L3 Require Import lin3e111_marg lin3e123_tg lin3e107_skel lin3f10_guard lin3f14_frozen lin3e714_step lin3e707_cost lin3e35_hcr lin3e93_sweep.
Local Open Scope nat_scope.
Lemma lift_any r X a k h q b s :
 rOK r -> (0<=X)%Z -> a+35<=q ->
 margin r X k h q b s -> margin (r+1) (p4 a) k h q b s.
Proof.
 intros (R0 & R1) X0 L H.
 apply (lift_reserve r X (p4 a) k h q b s R0 X0);[rewrite p4_eq;apply Z.pow_nonneg;lia| |exact H].
 replace q with (a+(q-a)) by lia. rewrite !p4_eq,Nat2Z.inj_add,Z.pow_add_r by lia.
 set (A:=(4^Z.of_nat a)%Z). set (B:=(4^Z.of_nat (q-a))%Z).
 assert (A0:(0<=A)%Z) by (apply Z.pow_nonneg;lia).
 assert (B0:(4^35<=B)%Z) by (apply Z.pow_le_mono_r;lia).
 change (4^35)%Z with 1180591620717411303424%Z in B0.
 assert (E:(r*(r+1)*256<=2*B)%Z) by nia.
 replace (r*(r+1)*(256*A))%Z with (A*(r*(r+1)*256))%Z by ring.
 replace (2*(A*B))%Z with (A*(2*B))%Z by ring.
 apply Z.mul_le_mono_nonneg_l;assumption.
Qed.
Lemma frozen_one r X h q p s g :
 rOK r -> (64<=X)%Z -> 64<=q ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z ->
 bchk p g=true -> margin r X KE h q 1 s ->
 exists a,vfrzW s p g=Some a /\ pW s p=p /\ bnW s p=bneed p /\
  margin r X KE (flipH h) (if Nat.eqb h 1 then S q else q) 0 a.
Proof.
 intros R0 A Q L U G F.
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & _ & -> & R).
 assert (K:kfrzX (KE,h,q,1)=Some (KE,flipH h,(if Nat.eqb h 1 then S q else q),0)) by reflexivity.
 destruct (vfrzX_mg KE Hd q I p g m ltac:(lia) M B L G
   (kfrzX_law _ _ _ _ _ _ K R)) as (a & E & H & T).
 exists a. split;[exact E|]. split;[reflexivity|]. split;[reflexivity|]. split.
 - eapply vfrzX_sk;[exact E|exact F|exact K].
 - eexists. split;[exact H|]. unfold rOK,keep,frzM,frzroom in *. cbn [isV] in *. nia.
Qed.
Lemma upper_room P q :
 let p:=2*P+3 in 128<=P -> q<=limit (2*P+1) ->
 (BQ q<=Z.of_N (6*LpN p))%Z /\ (Z.of_N (6*LpN p)+40<=32*p4 (2*P+4))%Z /\
 (BQ q<=p4 (2*P+4))%Z.
Proof.
 intros p L Q. pose proof (small_cost (2*P+1) q ltac:(lia) Q) as C.
 pose proof (pow4_L p) as E. rewrite <-p4_eq in E.
 replace (S p) with (2*P+4) in E by (unfold p;lia).
 pose proof (big_price (2*P+1) ltac:(lia)) as F.
 replace (2*P+4) with (S (S (S (2*P+1)))) in * by lia. rewrite !p4S' in *.
 rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z. lia.
Qed.
Theorem large_word r X P q s G g :
 let p:=2*P+3 in let Y:=p4 (Pnx P) in
 rOK r -> rOK (r+2) -> (0<=X)%Z -> 128<=P -> 2*P+39<=q -> q+p+1<=limit (2*P+1) ->
 (BQ q<=Z.of_N G<=64*p4 (2*P+4))%Z -> rN G=1 ->
 bchk p g=true -> (BQ (S q+p)<=Z.of_N (g-bneed p)<=64*Y)%Z ->
 margin r X KE 0 q 3 s ->
 exists a b,vmk s G=Some a /\ vitemV a (Bword P g)=Some b /\
  margin (r+2) Y K1 1 (q+p+3) (rN (g-bneed p)) b.
Proof.
 intros p Y R0 R2 X0 L Q U [Gl Gu] Gr Chk Gp H.
 assert (R1:rOK (r+1)) by (unfold rOK in *;lia).
 destruct (upper_room P (S q) L ltac:(unfold p in U;lia)) as (Rm & Sc & Bq).
 fold p in Rm,Sc.
 pose proof (big_price (2*P+4) ltac:(lia)) as X1.
 assert (Bq0:(BQ q<=p4 (2*P+4))%Z) by (exact (proj2 (proj2 (upper_room P q L ltac:(unfold p in U;lia))))).
 pose proof (lift_any r X (2*P+4) KE 0 q 3 s R0 X0 ltac:(lia) H) as H1.
 destruct (bank_marker (r+1) _ KE 0 q 3 s G ltac:(unfold rOK in R1;lia) Bq0 X1 ltac:(lia)
   ltac:(discriminate) H1 Gl Gu) as (a & Mk & H2).
 rewrite Gr in H2.
 destruct (frozen_one (r+1) _ 0 (S q) p a g R1 X1 ltac:(lia) Rm Sc Chk H2) as (c & Eq & Pw' & Bw & Next).
 cbn [Nat.eqb flipH] in Next.
 assert (Lm:limit (2*P+1)<=limit (2*P+4)) by (unfold limit;apply Nat.pow_le_mono_l;lia).
 assert (Lim:S q+p<=limit (2*P+4)) by lia.
 destruct (units_from (r+1) (2*P+4) 1 (S q) 0 c p R1 ltac:(lia) ltac:(unfold p;lia) ltac:(lia) Lim
   ltac:(left;reflexivity) Next) as (d & V & Last).
 pose proof (lift_any (r+1) (p4 (2*P+4)) (Pnx P) KE 1 (S q+p) 2 d R1 ltac:(lia) ltac:(unfold Pnx,p;lia) Last) as Last2.
 replace (r+1+1)%Z with (r+2)%Z in Last2 by lia.
 destruct (end_false (r+2)%Z _ 1 (S q+p) d (g-bneed p)%N R2 (big_price (Pnx P) ltac:(unfold Pnx;lia))
   ltac:(lia) Gp Last2) as (y & O & End).
 exists a,y. split;[exact Mk|]. split.
 - cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
 - replace (q+p+3) with (S q+p+2) by lia. exact End.
Qed.
