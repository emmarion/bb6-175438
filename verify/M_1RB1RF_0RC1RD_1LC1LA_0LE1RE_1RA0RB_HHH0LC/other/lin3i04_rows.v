From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e227_upper lin3e570_row lin3e653_start lin3e584_row lin3e584_plan lin3e565_tail lin3e641_seed lin3e687_link lin3e763_facts lin3e648_wide lin3e586_orbit lin3e318_ratio lin3e641_band lin3e641_begin lin3e573_order lin3e586_gain lin3e647_price lin3e653_find lin3e653_site lin3e38_lvl.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma pin_deadline d r m h :
 (m<=S h)%nat -> (forall u,(u<=h)%nat -> rowPrice d r u<=dM d) -> limitAt d r m=m.
Proof.
 intros B H. destruct (limit_spec d r m) as (L & [A|A] & _);[exact A|].
 destruct (Nat.eq_dec (limitAt d r m) m) as [J|J];[exact J|].
 specialize (H (limitAt d r m) ltac:(lia)). lia.
Qed.
Lemma account_capital k z a : (1<=z)%nat -> (z+a+6=k)%nat ->
 totalR (accountAt k z)=capital (profile k z) (amount k z).
Proof.
 intros L E. destruct (ready_all k z a ltac:(lia) L E) as (_ & _ & (_ & _ & _ & W)). exact W.
Qed.
Theorem pin_credit k z a m :
 (1<=z)%nat -> (z+a+6=k)%nat -> (m<=S (bound_age a))%nat ->
 limitAt (profile k z) (amount k z) m=m.
Proof.
 intros L Ek B. assert (K:(7<=k)%nat) by lia.
 pose proof (proj1 (profiles k z K ltac:(lia))) as D.
 pose proof (generated_facts k z a L ltac:(lia)) as F.
 apply (pin_deadline _ _ m (bound_age a) B). intros u U.
 exact (credit_high k _ _ _ a u ltac:(lia) (proj1 (proj1 F)) D eq_refl U).
Qed.
Theorem fourth_squeeze k a h :
 (k=a+7)%nat -> (S h<thirdLength (horizonY k))%nat ->
 (forall u,(u<=h)%nat -> rowPrice (profile k 0) (amount k 0) u<=dM (profile k 0)) ->
 tollL (PL k 4)<=rowPrice (profile k 0) (amount k 0) (S h) ->
 fourthAge k=S h.
Proof.
 intros Ek M Safe T. assert (K:(7<=k)%nat) by lia.
 destruct (fourth_credit k a Ek) as (P & _ & _ & _).
 pose proof (limit_spec (profile k 0) (amount k 0) (thirdLength (horizonY k))) as Q.
 change (priceStop (profile k 0) (amount k 0) (thirdLength (horizonY k)) (fourthAge k)) in Q.
 destruct Q as (L & A & Pr).
 assert (Md:dM (profile k 0)=lin3e586_gain.ceiling (dP (profile k 0))) by reflexivity.
 rewrite P in Md. unfold lin3e586_gain.ceiling in Md.
 pose proof (toll_ratio (PL k 4) (regPL k 4 ltac:(lia))) as R. cbv zeta in R. rewrite <-Md in R.
 destruct R as (_ & R1 & R2 & _).
 assert (Lo:(h<fourthAge k)%nat).
 { destruct (le_lt_dec (fourthAge k) h) as [J|J];[|exact J]. exfalso.
   destruct A as [A|A];[lia|]. specialize (Safe _ J). lia. }
 assert (Up:~(S h<fourthAge k)%nat).
 { intro J. specialize (Pr (S h) J). lia. }
 lia.
Qed.
