From L3 Require Import d0_to_e18_cycle e197_to_e356_size e206_to_e482_bill e206_to_e618_low e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact
 e306_to_e534_residue e311_to_e525_entry e39_to_w48_pow e495_to_e498_short e53_to_e231_rear e93_to_e191_boundary e9_to_e16_pi.
From BusyCoq Require TM.
From L3 Require lin3e221_loop.
Import lin3e20_zone lin3e41_tow lin3e223_place lin3e279_rows lin3e366_train lin3e233_mark lin3e526_stop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e476_step lin3e233_train.
Import lin3e529_join lin3e525_tick lin3e476_step lin3e233_train lin3e299_loose lin3e539_limit lin3e539_unwind lin3e521_scale lin3e540_cross lin3e540_touch.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Section Far. Context {ic:lin3e476_step.Far}.
Lemma short_grows j p : p<sizeD j (p-2).
Proof. unfold sizeD,lin3e233_train.z3. lia. Qed.
Inductive actionAt (P:nat) (r:Z) : bool -> nat -> list lev -> bool -> nat -> list lev -> Prop :=
| onward db p z w :
   Rise P r z w -> actionAt P r db p z db p w
| turnShort d ds row ss p :
   let a:=d::ds in let b:=row::ss in
   let j:=lin3e279_rows.child_size a in let e:=sizeD j (p-2) in
   dP d=P -> stops d ds row ss r -> scales3 j (p-2) ->
   actionAt P r true p (zoneT a b []) false e (newRows a b r p)
| turnContact ds ss C x v p :
   descend P ds ss r C x v -> spacing C p ->
   actionAt P r false p (zoneT ds ss [loose C v]) true (dbHeight C p)
      (refill ds ss r (Z.to_nat (reward C p x v))).
Definition visit ka Q := actionAt (upperP ka) (atDate ka Q).
End Far.
