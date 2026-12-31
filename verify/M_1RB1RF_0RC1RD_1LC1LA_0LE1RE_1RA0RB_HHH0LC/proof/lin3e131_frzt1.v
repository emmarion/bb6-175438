From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require Import e126_to_e402_gate e111_conv_to_int.
From L3 Require lin3b1_jump lin3e82_word lin3e93_sweep lin3e105_skel.
Import lin3e82_word lin3e93_sweep lin3e105_skel lin3e111_marg lin3e126_read.
Local Open Scope nat_scope.
Unset Lia Cache. Unset Nia Cache.

(* Six ways to meet a frozen word. Even K1 and V at 1
   use the same shorter train. *)
Inductive contactType := FromE | FromOdd | FromEven | FromV1 | FromV2 | FromV3.
Definition sourceK t := match t with FromE => KE | FromOdd | FromEven => K1 | _ => KV end.
Definition accepts t b : Prop :=
  match t with FromE => True | FromOdd => b=1 \/ b=3 | FromEven => b=0 \/ b=2
             | FromV1 => b=1 | FromV2 => b=2 | FromV3 => b=3 end.
(* what the wake does to the register, as a row of the table of the words *)
Definition contact t : row := match t with
  | FromE => Row KE true 1 (-8) 0 0 | FromOdd => Row K1 true 1 (-56) 0 0 | FromEven => Row KE false 1 5 0 0
  | FromV1 => Row KE true 0 5 0 0 | FromV2 => Row KE true 0 10 0 0 | FromV3 => Row KE true 0 13 0 0 end.
(* the next residue, size and head count; the residue is the one of an ordinary gap *)
Definition nextB t := match t with FromOdd => 0 | FromEven => 1 | FromV1 => 5 | _ => 4 end.
Definition nextQ t h q := match t with FromEven => S q | FromV1 | FromV2 | FromV3 => q+h-1 | _ => q+h end.
Definition nextH t h := match t with FromEven => h | _ => 1-h end.
Definition train_size t p := match t with FromEven | FromV1 => p-1 | _ => p end.

(* The residue depends on the gap too: the row alone does not give it. At width at least two the edge contributes a multiple of eight. *)
Definition contactValue t (z I room:Z) := let e := contact t in
  ((if turn e then (p4 (more e)*(z-I)+plus e)/2 else p4 (more e)*I+plus e) - room)%Z.
Definition contactResidue t b c room : Prop :=
  forall I, bokP b (bres I) ->
    accepts t (bres I) /\ forall w, bokP c (bres (contactValue t (8*w) I room)).
Local Opaque p4.
Lemma contact_residue t b p : (forall d, bokP b d -> accepts t d) -> contactResidue t b (nextB t) (Z.of_N (6 * lin3b1_jump.LpN p)).
Proof.
  intros C I E. specialize (C _ E). split; [exact C|]. intro w. pose proof (LpN_m4 p).
  destruct t; unfold contactValue; cbn [contact turn more plus accepts nextB] in *; rewrite ?p4_0, ?p4_1; unfold bokP, bres in *; lia.
Qed.
Lemma contact_fits t Hd q I b c room : 2 <= q -> contactResidue t b c room -> bokP b (bres I) -> hok Hd = true ->
  fits (next (contact t) (sourceK t, Hd, q, I) room) (kind (contact t), nextH t (length Hd), nextQ t (length Hd) q, c).
Proof.
  intros Q C B HH. pose proof (p4_pred q ltac:(lia)) as P. destruct (C I B) as [_ W].
  destruct Hd as [|h [|? ?]]; [pose proof (W (p4 (q - 1))) as V|pose proof (W (2 * p4 (q - 1))%Z) as V|discriminate HH];
    destruct t; unfold next, zl, fits, contactValue in *; cbn [contact turn more plus kind nextH nextQ length] in *; rewrite ?P;
    (split; [reflexivity|]; split; [reflexivity|]; split; [lia|]);
    match goal with |- bokP _ (bres ?a) => match type of V with bokP _ (bres ?d) => replace a with d; [exact V|] end end; f_equal; try (do 3 f_equal); lia.
Qed.
