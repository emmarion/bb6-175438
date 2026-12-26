From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e115_entry lin3e89_pop lin3e89_arr lin3e89_climb lin3e92_inv lin3e355_mass lin3e35_wok.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma charge_div ka a : EntryOKb ka a=true -> bA15 ka a mod 15=0.
Proof.
 unfold EntryOKb. intro H. repeat rewrite andb_true_iff in H.
 apply Z.eqb_eq. tauto.
Qed.
Lemma offset_mod ka a : EntryOKb ka a=true ->
 remT ka (i6K ka a) 2 mod 4=1 -> gZ ka a mod 2=0 ->
 correction ka a mod 4=1.
Proof.
 intros H R G. pose proof (charge_div ka a H) as D. clear H.
 unfold correction,roomK,bA15,fZ in *. lia.
Qed.
Lemma rem_one ka i : (3<=ka)%nat -> valOKh ka i 2 -> remT ka i 2 mod 4=1.
Proof.
 intros K H. pose proof (remT_resH ka K _ _ (le_n 2) H) as R.
 assert (C:clK ka mod 4=1) by (apply clK_m4;auto).
 pose proof (Z.div_mod (remT ka i 2) (mZ (hK ka)) ltac:(pose proof (mZ_pos (hK ka));lia)) as D.
 rewrite R in D. unfold mZ in D. rewrite Nat2Z.inj_succ,Z.pow_succ_r,<-Z.mul_assoc in D by lia.
 clear - C D. lia.
Qed.
Lemma offset_five : EntryOKb 5 1=true -> correction 5 1 mod 4=1.
Proof.
 intro H. apply offset_mod;[exact H| |vm_compute;reflexivity].
 apply rem_one;[lia|]. unfold valOKh;vm_compute;congruence.
Qed.
