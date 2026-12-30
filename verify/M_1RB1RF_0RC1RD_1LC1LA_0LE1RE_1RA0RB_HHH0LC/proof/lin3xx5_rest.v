From L3 Require Import e15_to_e17_bval e206_to_e618_low e210_to_e690_price e221_to_e308_gate e331_to_e709_stage e33_to_e509_amount
 e35_to_e702_origin e37_to_e127_toti e39_to_w48_pow e83_to_e105_model e89_to_e493_accept e89_to_e701_range e9_to_e16_pi.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require lin3e134_tok lin3e35_kap lin3f14_gap lin3e93_sweep.
Import lin3e35_kap lin3e37_lean lin3e222_guard lin3e222_pair lin3e92_inv lin3e92_crossz lin3e308_gate lin3e701_range lin3e83_law lin3e221_blocks lin3e38_sz
 lin3e35_cst lin3e707_token lin3e42_fast lin3e17_law.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition Bp (a:Z) : Z := 38400*(a*a*a)+1920*(a*a)-80*a-4.
Lemma deficit_form ka i j : (3<=ka)%nat -> (2<=j)%nat -> expOK i j ->
 15*deficit ka i j=Bp (2^pK ka)*Yq ka i j-480*2^pK ka-1280*uK ka-292.
Proof.
 intros K J E. rewrite (lin3e134_tok.Price.amount_exact ka i j K J E).
 unfold lin3e134_tok.Price.charge15,Bp. ring.
Qed.
Lemma prod_alg a X P u m x2 x4 c0 pr :
 60*x2=Bp a*(1021*m)-480*a-1280*u-180*P-532 -> 60*x4=Bp a*(256*1021*m)-480*a-1280*u-180*P-532 ->
 15*c0=4096*(X*X)+5760*(P*X)+7200*X+225*P+374 -> pr=(128*X+1)*x2+c0+4*x4 ->
 60*pr=1021*Bp a*m*(128*X+1025)+16384*(X*X)-39296*X-61440*(a*X)-163840*(u*X)-2400*a-6400*u-1164.
Proof.
 intros H2 H4 HC ->.
 replace (60*((128*X+1)*x2+c0+4*x4)) with (128*X*(60*x2)+60*x2+4*(60*x4)+4*(15*c0)) by ring.
 rewrite H2,H4,HC. ring.
Qed.
Lemma rem_form ka i j : (3<=ka)%nat -> (2<=j)%nat -> expOK i j ->
 60*remT ka i j=Bp (2^pK ka)*Yq ka i j-480*2^pK ka-1280*uK ka-180*Z.of_nat (PK ka)-532.
Proof.
 intros K J E. pose proof (deficit_form _ _ _ K J E) as D. unfold deficit in D. lia.
Qed.
Theorem produced_form ka i t : (3<=ka)%nat -> lin3e224_class.largeExp ka i t ->
 let a:=2^pK ka in let X:=4^Z.of_nat (PK ka) in let m:=amount ka i t in
 60*Z.of_nat (produced ka i t)=1021*Bp a*m*(128*X+1025)+16384*(X*X)-39296*X-61440*(a*X)-163840*(uK ka*X)-2400*a-6400*uK ka-1164.
Proof.
 intros K LE.
 assert (E:expOK i (2+t)) by (unfold lin3e224_class.largeExp,expOK in *;lia).
 cbv zeta. rewrite (cycle_exact ka i t K E). unfold cycleGap.
 destruct (lin3e308_factor.four_amounts ka i t K LE) as (A2 & A4 & _).
 pose proof (rem_form ka (i+2) (S (2+t)) K ltac:(lia) ltac:(unfold expOK in *;lia)) as R2.
 pose proof (rem_form ka (i+4) (S (2+t)) K ltac:(lia) ltac:(unfold expOK in *;lia)) as R4.
 change (Yq ka (i+2) (S (2+t))) with (amount ka (i+2) (S t)) in R2.
 change (Yq ka (i+4) (S (2+t))) with (amount ka (i+4) (S t)) in R4.
 rewrite A2 in R2. rewrite A4 in R4.
 eapply prod_alg;[exact R2|exact R4|exact (lin3f14_gap.c0_form ka K)|].
 change (AvK ka) with (128*4^Z.of_nat (PK ka)). ring.
Qed.
