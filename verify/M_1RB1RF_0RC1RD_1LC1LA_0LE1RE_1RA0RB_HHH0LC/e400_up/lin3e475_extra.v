From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e115_entry lin3e89_tokj lin3e89_climb lin3e9_inv lin3e35_wok lin3e92_crossz lin3e92_inv lin3e83_law.
Local Open Scope nat_scope.
From Coq Require Import Znumtheory.
From L3 Require Import lin3e475_shift.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition high_digit ka := 4^Z.of_nat (hK ka).
Definition shifted ka := clK ka + high_digit ka.
Lemma extra_digit ka : (3<=ka)%nat ->
 (mZ (hK ka) | -(5*Bq ka-1)*Yq ka (i8K ka 0) 3+15*high_digit ka).
Proof.
 intro K. destruct (multiple4 ka K) as (b & u & B & U).
 unfold Yq,cqK. rewrite U,B,p2_pow,exponent_shift.
 replace (2*Z.of_nat (hK ka)+4*Z.of_nat 0) with (2*Z.of_nat (hK ka)) by lia.
 rewrite Z.pow_mul_r by lia. change (2^2) with 4.
 change (1021^Z.of_nat (3-2)) with 1021.
 unfold high_digit,mZ. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 exists (-5*b*(1479*(87+30*(4*u))*1021)+1479*30*u*1021+32843787). ring.
Qed.
Lemma shifted_tok ka : (3<=ka)%nat ->
 (mZ (hK ka) | tokJ ka (i8K ka 0) 3 - (KRv ka + 6 - 3 * shifted ka)).
Proof.
 intro Hk. set (i:=i8K ka 0).
 pose proof (pK_big ka ltac:(lia)) as Hp.
 assert (Hh : (hK ka <= ka + 5)%nat) by (unfold hK; destruct (Nat.odd ka); lia).
 destruct (Yq_form ka i 3 ltac:(lia) ltac:(unfold i;rewrite exponent_shift;lia)) as (z & Ez & _).
 apply (Gauss _ 5); [|apply mZ_rp5].
 replace (5 * (tokJ ka i 3 - (KRv ka + 6 - 3 * shifted ka)))
   with (15*2^(pK ka+3) + (-(5*Bq ka-1)*Yq ka i 3 + 15*high_digit ka) +
      (15*clK ka-107+1010*4^Z.of_nat ka)).
 2:{ rewrite (tokJ_5 ka i 3 z Ez), Ez. unfold shifted,KRv. rewrite !p2_pow.
     fold (lin3e83_law.uK ka). rewrite (pK_l ka), (uK_l ka ltac:(lia)). ring. }
 apply Z.divide_add_r; [apply Z.divide_add_r|].
 - apply Z.divide_mul_r. apply mZ_div2. lia.
 - exact (extra_digit _ Hk).
 - apply Z.mod_divide; [pose proof (mZ_pos (hK ka)); lia|]. apply clK_15. exact Hk.
Qed.
Definition alt_res ka := shifted ka mod mZ (hK ka).
Theorem offset_zero ka : (3<=ka)%nat ->
 remT ka (i8K ka 0) 3 mod mZ (hK ka)=alt_res ka.
Proof.
 intro H. pose proof (shifted_tok _ H) as D.
 pose proof (tok_div3 ka H (i8K ka 0) 3 ltac:(lia)
    ltac:(unfold expOK;rewrite exponent_shift;lia)) as E.
 rewrite (KR_val ka H) in E.
 pose proof (mZ_pos (hK ka)) as P.
 assert (A:(mZ (hK ka) | remT ka (i8K ka 0) 3-shifted ka)).
 { apply (Gauss _ 3); [|apply mZ_rp3].
   replace (3*(remT ka (i8K ka 0) 3-shifted ka))
     with (- (tokJ ka (i8K ka 0) 3 - (KRv ka+6-3*shifted ka))) by lia.
   apply Z.divide_opp_r. exact D. }
 destruct A as (q & Q).
 replace (remT ka (i8K ka 0) 3) with (shifted ka+q*mZ (hK ka)) by lia.
 rewrite Z.mod_add by lia. reflexivity.
Qed.
