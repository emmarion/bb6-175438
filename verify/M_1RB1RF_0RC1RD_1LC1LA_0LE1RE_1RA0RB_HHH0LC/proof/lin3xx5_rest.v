From L3 Require Import e105_to_e707_train e115_to_e362_gate e12_to_e17_bval e184_to_e227_upper e222_to_e364_carry e26_to_e485_digits
 e308_factor_to_test e30_to_e40_chk e33_to_e115_p10 e39_to_w08_pow e714_to_x04_gap e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor
 f14_to_v04_gain v04_band_to_bsite.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require lin3e35_kap lin3e9_unit lin3e93_sweep.
Import lin3e35_kap lin3e37_lean lin3e222_guard lin3e222_pair lin3e92_inv lin3e92_crossz lin3e308_gate lin3e701_range lin3e83_law lin3e221_blocks
 lin3e38_sz lin3e38_lvk lin3e35_cst lin3e9_unit lin3e707_token lin3e722_gap lin3f14_gap lin3e42_fast lin3e93_sweep lin3e17_law.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma c0_form ka : (3<=ka)%nat -> let X:=4^Z.of_nat (PK ka) in let P:=Z.of_nat (PK ka) in
 15*(OGK ka-4-KKv ka-UKKv ka)=4096*(X*X)+5760*(P*X)+7200*X+225*P+374.
Proof.
 intros K. cbv zeta.
 assert (R:RegA (PK ka)) by exact (regA_PL ka 0 K).
 pose proof (proj1 R) as U.
 rewrite <-(OGf_eq _ R).
 rewrite (UoP_K ka K),(KdP_K ka K),(KR_R _ U). unfold OGf,PEf,KRf,Cwf,Lz.
 pose proof (L_A _ U) as L.
 assert (C:cKf (PK ka)=cK (PK ka)) by (unfold cKf;rewrite <-cK_closed,Z.mul_comm,Z.div_mul by lia;reflexivity).
 rewrite C. pose proof (cK_closed (PK ka)) as CK.
 assert (P1:(5<=PK ka)%nat) by (pose proof (proj1 (large_scale ka K));unfold PK;lia).
 assert (E1:4*4^Z.of_nat (2*S (PK ka)-3)=4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka)).
 { rewrite <-Z.pow_add_r by lia. change 4 with (4^1) at 1. rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 assert (E2:16^Z.of_nat (S (PK ka))=16*(4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka))).
 { change 16 with (4^2) at 1. rewrite <-Z.pow_mul_r,<-Z.pow_add_r by lia. change 16 with (4^2). rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 assert (E3:4^Z.of_nat (S (PK ka))=4*4^Z.of_nat (PK ka)) by (rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity).
 rewrite E2,E3 in CK.
 replace (Z.of_nat (2*S (PK ka)+2)) with (2*Z.of_nat (PK ka)+4) by lia.
 set (Q:=4^Z.of_nat (2*S (PK ka)-3)) in *.
 set (A:=4^Z.of_nat (PK ka)) in *. set (P:=Z.of_nat (PK ka)) in *.
 set (L0:=Z.of_N (lin3b1_jump.LpN (PK ka))) in *.
 assert (AL:A*L0*3=4*(A*A)-A) by nia.
 assert (X:A*(24*L0-9*P-4+(-12*L0-3*P-16))=12*(A*L0)-12*(P*A)-20*A) by ring.
 rewrite X. clearbody Q A P L0 . clear X C R U.
 set (AA:=A*A) in *. set (PAv:=P*A) in *. set (AL0:=A*L0) in *. replace (P*A) with PAv by reflexivity.
 lia.
Qed.
Definition Bp (a:Z) : Z := 38400*(a*a*a)+1920*(a*a)-80*a-4.
Lemma rem_alg a u P Y z x : Y=5*z+2 -> 3*(12*P+16+4*x)=7680*(a*a*a*Y)+384*(a*a*Y)-16*(a*Y)-96*a-256*u-4*z-60 ->
 60*x=Bp a*Y-480*a-1280*u-180*P-532.
Proof. intros -> H. unfold Bp. lia. Qed.
Lemma prod_alg a X P u m x2 x4 c0 pr : X=16*(a*a*a*a) ->
 60*x2=Bp a*(1021*m)-480*a-1280*u-180*P-532 -> 60*x4=Bp a*(256*1021*m)-480*a-1280*u-180*P-532 ->
 15*c0=4096*(X*X)+5760*(P*X)+7200*X+225*P+374 -> pr=(128*X+1)*x2+c0+4*x4 ->
 60*pr=1021*Bp a*m*(128*X+1025)+16384*(X*X)-39296*X-61440*(a*X)-163840*(u*X)-2400*a-6400*u-1164.
Proof.
 intros EX H2 H4 HC ->.
 replace (60*((128*X+1)*x2+c0+4*x4)) with (128*X*(60*x2)+60*x2+4*(60*x4)+4*(15*c0)) by ring.
 rewrite H2,H4,HC. ring.
Qed.
Lemma rem_form ka i j : (3<=ka)%nat -> (2<=j)%nat -> expOK i j ->
 60*remT ka i j=Bp (2^pK ka)*Yq ka i j-480*2^pK ka-1280*uK ka-180*Z.of_nat (PK ka)-532.
Proof.
 intros K J E. destruct (lin3v04_band.deficit_Y ka i j K J E) as (z & Z0 & _ & D & _). cbv zeta in D.
 unfold deficit in D. rewrite Z0. exact (rem_alg _ _ _ _ z _ eq_refl D).
Qed.
Theorem produced_form ka i t : (3<=ka)%nat -> lin3e224_class.largeExp ka i t -> enables ka (i+2) (S t) -> enables ka (i+4) (S t) ->
 let a:=2^pK ka in let X:=4^Z.of_nat (PK ka) in let m:=amount ka i t in
 60*Z.of_nat (produced ka i t)=1021*Bp a*m*(128*X+1025)+16384*(X*X)-39296*X-61440*(a*X)-163840*(uK ka*X)-2400*a-6400*uK ka-1164.
Proof.
 intros K LE E2 E4. cbv zeta. rewrite (computed_gap ka i t K E2 E4). unfold cycleGap.
 destruct (lin3e308_factor.four_amounts ka i t K LE) as (A2 & A4 & _).
 assert (X2:expOK (i+2) (S (2+t))) by (destruct E2 as (V & _);unfold expOK,valOK in *;lia).
 assert (X4:expOK (i+4) (S (2+t))) by (destruct E4 as (V & _);unfold expOK,valOK in *;lia).
 pose proof (rem_form ka (i+2) (S (2+t)) K ltac:(lia) X2) as R2. pose proof (rem_form ka (i+4) (S (2+t)) K ltac:(lia) X4) as R4.
 change (Yq ka (i+2) (S (2+t))) with (amount ka (i+2) (S t)) in R2. change (Yq ka (i+4) (S (2+t))) with (amount ka (i+4) (S t)) in R4.
 rewrite A2 in R2. rewrite A4 in R4.
 pose proof (c0_form ka K) as C0. cbv zeta in C0.
 destruct (lin3v04_band.deficit_Y ka i (2+t) K ltac:(lia) ltac:(destruct E2 as (V & _);unfold expOK,valOK in *;lia)) as (_ & _ & _ & _ & EX).
 apply (prod_alg (2^pK ka) (4^Z.of_nat (PK ka)) (Z.of_nat (PK ka)) (uK ka) (amount ka i t) (remT ka (i+2) (S (2+t))) (remT ka (i+4) (S (2+t))) (OGK ka-4-KKv ka-UKKv ka));[exact EX|exact R2|exact R4|exact C0|].
 change (AvK ka) with (128*4^Z.of_nat (PK ka)). ring.
Qed.
