From BusyCoq Require TM.
From L3 Require lin3d18_frame lin3d25_comp lin3m2_rcfg lin3s6_kd.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3e96_ind lin3e35_cst.
Import ListNotations.
From L3 Require Import lin3e218_space lin3e218_zero lin3e218_return lin3e221_place lin3e221_loop lin3h04_contact lin3e223_place lin3e369_relay lin3e370_prime lin3e225_path lin3e225_resume lin3e226_space lin3e227_start lin3b2_rle lin3e20_zone lin3e532_budget lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma charge_floor p c : 1<=p -> (-5*Z.of_nat p<=chargeChild p c)%Z.
Proof.
 intro Hp. unfold chargeChild.
 pose proof (lin3d18_frame.UO_nonneg p _ (2*Lp p-2) (or_intror eq_refl) ltac:(lia)) as U.
 fold (lin3d25_comp.Uout p) in U.
 rewrite <-lin3m2_rcfg.KdF_eq,<-lin3s6_kd.KdC_eq,(lin3e35_cst.KdC_gen p Hp).
 pose proof (lin3e35_cst.kapG_le 1 p) as Kp. lia.
Qed.
Definition irr_tagged3 n Fb g r src :=
 let ka:=level n in let z:=lin3e218_return.depth n in
 exists y b Rt dst e b0 Y Hh s,
 let V:=contactV n e b0 Y in let m:=count0 z V (contactB n e b0 Y) in
 let y1:=remainderAt ka 9 0 (gapAfter ka 9 0 m) s in
 (p4 (exitSize n)<=Z.of_nat y<=16*p4 (exitSize n))%Z /\ (16*p4 (exitSize n)<=Z.of_nat b)%Z /\
 (Z.of_nat b<=Z.of_nat g+5*Z.of_nat (childP n))%Z /\
 ((Z.of_nat y+Z.of_nat b) mod 4=(Z.of_nat y1+Z.of_nat Hh) mod 4)%Z /\
 (forall res, exitSize n<=res -> lin3e218_space.ample res g ->
   lin3e532_budget.creditAt res (exitSize n) b) /\
 tailAt n b r=den Rt 0inf /\ src -[tm]->+ dst /\
 RelayAt n true 16 17 2 (Lres (S n) Fb) (denZ (upperP ka) (zStart ka y) Rt) dst.
