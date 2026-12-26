From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b1_jump lin3e51_wakef lin3e51_vbf lin3e93_sweep lin3e105_skel lin3e107_sweep.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition kfrzX (K : skel) : option skel :=
  let '(k, hl, q, bp) := K in
  match k with
  | KE => kfrz (k, hl, q, bp)
  | K1 => if bp =? 3 then Some (K1, flipH hl, (if Nat.eqb hl 1 then S q else q), 0) else None
  | KV => if bp =? 1 then Some (KE, flipH hl, (if Nat.eqb hl 1 then q else q - 1), 5) else None
  end.
Lemma p4_m4 q : 1 <= q -> exists e, p4 q = (4 * e)%Z.
Proof. intro H. destruct q as [|q]; [lia|]. exists (p4 q). apply p4S'. Qed.
Theorem vfrzX_sk s p g2 s' K K' : vfrzX s p g2 = Some s' -> fits s K -> kfrzX K = Some K' -> fits s' K'.
Proof.
  destruct s as [[[k Hd] q] Iv], K as [[[k0 hl] q0] bp]. intros HV HF HK.
  destruct k.
  - destruct HF as (<- & HF). exact (vfrz_sk _ p g2 s' (KE, hl, q0, bp) K' HV (conj eq_refl HF) HK).
  - destruct HF as (<- & <- & <- & HB). unfold vfrzX in HV. cbv zeta in HV. cbn [kfrzX] in HK.
    pose proof (LpN_m4 p) as LM.
    destruct (bchk p g2 && Nat.eqb (bres Iv) 3)%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [_ CO]. apply Nat.eqb_eq in CO.
    destruct (bp =? 3) eqn:EB; [|discriminate]. apply Some_inj in HK. subst K'.
    destruct Hd as [|hd [|hd2 Hd]]; cbv zeta in HV; ifs HV; apply Some_inj in HV; subst s'; unfold fits, bokP, flipH; cbn [length Nat.eqb];
      (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); left; (split; [lia|]);
      unfold bres in *; generalize dependent (p4 q); generalize dependent (LpN p); intros; lia.
  - destruct HF as (<- & <- & <- & HB). unfold vfrzX in HV. cbv zeta in HV. cbn [kfrzX] in HK.
    pose proof (LpN_m4 (p - 1)) as LM.
    destruct (bchkV p g2 && Nat.eqb (bres Iv) 1)%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [_ CO]. apply Nat.eqb_eq in CO.
    destruct (bp =? 1) eqn:EB; [|discriminate]. apply Some_inj in HK. subst K'.
    destruct Hd as [|hd [|hd2 Hd]]; cbv zeta in HV; ifs HV; bools;
      (assert (HQ : 1 <= q) by lia); destruct (p4_m4 q HQ) as [e Ee];
      apply Some_inj in HV; subst s'; unfold fits, bokP, flipH; cbn [length Nat.eqb];
      (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); right; right; (split; [reflexivity|]);
      unfold bres in *; rewrite Ee; generalize dependent (LpN (p - 1)); intros; lia.
Qed.
