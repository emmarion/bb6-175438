From L3 Require Import d0_to_e18_cycle e197_to_e356_size e206_to_e482_bill e206_to_e618_low e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact
 e306_to_e534_residue e311_to_e525_entry e39_to_w48_pow e495_to_e498_short e53_to_e231_rear e93_to_e191_boundary e9_to_e16_pi.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import lin3e20_zone lin3e41_tow lin3e279_rows lin3e366_train lin3e233_mark lin3e526_stop lin3e537_drive lin3e577_tick
 lin3e529_join lin3e233_train lin3e299_loose lin3e539_limit lin3e539_unwind lin3e521_scale lin3e371_end.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache. Unset Nia Cache.

Lemma short_grows j p : p<sizeD j (p-2).
Proof. unfold sizeD,lin3e233_train.z3. lia. Qed.

(* The suffix determines the entering height at contact and the two
   prices. The choice of a visit never needs the remaining gap. *)
Record charges := Charges {
 contactHeight : nat -> nat;
 contactScale : nat -> nat -> Prop;
 contactFee : nat -> nat -> Z -> Z -> Z;
 shortFee : nat -> nat -> Z -> nat -> Z
}.
Definition regularFees := Charges (fun p=>p) spacing reward lin3e366_drop.returnD.
Definition shortReturn F ds ss r p :=
 let j:=lin3e279_rows.child_size ds in
 let fee:=shortFee F j (p-2) (lin3e626_leaf.leafReading ds ss r) (lin3e626_leaf.leafMass ds ss r) in
 zoneT ds (lin3e281_clear.cleared ds ss r (Z.to_N fee)) [].

Inductive rowStep (F:charges) (P:nat) (r:Z) : bool -> nat -> list lev -> bool -> nat -> list lev -> Prop :=
| ascendAt db p z w :
   goesUp P r z w -> rowStep F P r db p z db p w
| shortAt d ds row ss p :
   let a:=d::ds in let b:=row::ss in
   let j:=lin3e279_rows.child_size a in let e:=sizeD j (p-2) in
   dP d=P -> shortPath d ds row ss r -> scales3 j (p-2) ->
   rowStep F P r true p (zoneT a b []) false e (shortReturn F a b r p)
| contactAt ds ss C x v p :
   drives P ds ss r C x v -> contactScale F C p ->
   rowStep F P r false (contactHeight F p) (zoneT ds ss [loose C v]) true (dbHeight C (contactHeight F p))
      (refill ds ss r (Z.to_nat (contactFee F C p x v))).

Definition routeAt := rowStep regularFees.
Lemma route_order F P r a p z b e w : rowStep F P r a p z b e w -> p<=e.
Proof.
 intro V. destruct V.
 - exact (le_n _).
 - exact (Nat.lt_le_incl _ _ (short_grows j p)).
 - unfold dbHeight,endHeight. lia.
Qed.
