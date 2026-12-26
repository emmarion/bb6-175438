From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e89_tokj lin3e92_crossz lin3e83_law lin3e94_reg lin3e92_inv lin3e35_hcr lin3e221_next lin3e38_sz lin3e223_cycle.
Local Open Scope nat_scope.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e18_geo.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma far_index ka i j n :
 (3<=ka)%nat -> (2<=j)%nat -> expOK i j ->
 vv (crK ka) (remT ka (i+2*n) j)=256^Z.of_nat n*vv (crK ka) (remT ka i j).
Proof.
 intros K J E. induction n as [|n IH].
 - rewrite Nat.add_0_r. change (256^Z.of_nat 0) with 1. ring.
 - replace (i+2*S n)%nat with (i+2*n+2)%nat by lia.
   rewrite <- (remT_f ka K) by (unfold expOK in *;lia).
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. rewrite <-Z.mul_assoc,<-IH.
   unfold vv. ring.
Qed.
Definition margin ka i t := smallIndex ka (i+20) (2+t).
Theorem tiny_input ka i t :
 (3<=ka)%nat -> gates ka i t -> margin ka i t ->
 let v:=vv (crK ka) (remT ka i (2+t)) in
 1<=v /\ 100000000000000000000*v<=4^Z.of_nat (PK ka).
Proof.
 intros K ((A & H & _) & _) M v.
 assert (E:expOK i (2+t)) by (unfold expOK,valOKh in *;lia).
 pose proof (Yq_pos ka K i (2+t) ltac:(lia) E) as Z0.
 pose proof (Bq_pos ka) as B.
 split.
 - unfold v. rewrite (vv_tok ka K i (2+t) ltac:(lia) E).
   pose proof (Z.mul_pos_pos (17*Yq ka i (2+t)) (5*Bq ka-1) ltac:(lia) ltac:(lia)). lia.
 - assert (F:expOK (i+20) (2+t)) by (unfold expOK in *;lia).
   pose proof (cap_exp ka K (i+20) (2+t) ltac:(lia) F M) as C.
   destruct (remT_range ka K (i+20) (2+t) ltac:(lia) F C) as (_ & T & _).
   pose proof (regP ka K) as R. rewrite (AP_R _ R) in T.
   pose proof (L_A _ R) as L.
   pose proof (far_index ka i (2+t) 10 K ltac:(lia) E) as D.
   change (256^Z.of_nat 10) with 1208925819614629174706176 in D.
   change (2*10)%nat with 20%nat in D. fold v in D.
   pose proof (far_index ka i (2+t) 9 K ltac:(lia) E) as D9.
   change (2*9)%nat with 18%nat in D9. fold v in D9.
   pose proof (remT_f ka K (i+18) (2+t) ltac:(lia) ltac:(unfold expOK in *;lia)) as G.
   replace (i+18+2)%nat with (i+20)%nat in G by lia.
   destruct A as (_ & A). destruct (remT_range ka K i (2+t) ltac:(lia) E A) as (J & _).
   pose proof (hcr0_K ka K) as C0.
   assert (J9:0<=remT ka (i+18) (2+t)).
   { change (256^Z.of_nat 9) with 4722366482869645213696 in D9.
     unfold v,vv in D9. clear - D9 J C0. lia. }
   unfold vv in D. clear - G J9 T L D. lia.
Qed.
