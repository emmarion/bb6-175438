From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e39_inst lin3e41_tow lin3e227_upper lin3e570_row lin3e584_row lin3e584_plan lin3e763_facts lin3e318_ratio lin3e311_kappa lin3e550_scale lin3e586_gain lin3e653_find lin3e38_lvl lin3e305_room.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma all_constant k i : (6<=k)%nat -> kapT k i<=row_scale k i.
Proof.
 intro K. induction i as [|i IH];[exact (root_constant k K)|exact (next_constant k i ltac:(lia) IH)].
Qed.
Theorem row_squeeze k z a m h :
 (1<=z)%nat -> (z+a+6=k)%nat -> (S h<m)%nat ->
 (forall u,(u<=h)%nat -> rowPrice (profile k z) (amount k z) u<=dM (profile k z)) ->
 tollL (PL k (S (S (S (S z)))))<=rowPrice (profile k z) (amount k z) (S h) ->
 limitAt (profile k z) (amount k z) m=S h.
Proof.
 intros L Ek M Safe T. assert (K:(7<=k)%nat) by lia.
 pose proof (generated_facts k z a L ltac:(lia)) as F.
 destruct (proj1 (proj1 F)) as (P & _ & _ & _). unfold rowIndex in P.
 pose proof (limit_spec (profile k z) (amount k z) m) as (Lq & A & Pr).
 assert (Md:dM (profile k z)=lin3e586_gain.ceiling (dP (profile k z))) by reflexivity.
 rewrite P in Md. unfold lin3e586_gain.ceiling in Md.
 pose proof (toll_ratio (PL k (S (S (S (S z))))) (regPL k _ ltac:(lia))) as R. cbv zeta in R. rewrite <-Md in R.
 destruct R as (_ & R1 & R2 & _).
 set (v:=limitAt (profile k z) (amount k z) m) in *.
 assert (Lo:(h<v)%nat).
 { destruct (le_lt_dec v h) as [J|J];[|exact J]. exfalso.
   destruct A as [A|A];[lia|]. specialize (Safe _ J). lia. }
 assert (Up:~(S h<v)%nat).
 { intro J. specialize (Pr (S h) J). lia. }
 lia.
Qed.
