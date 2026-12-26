From L3 Require lin3e221_loop lin3e476_step lin3e584_plan lin3e686_select lin3e690_price lin3e756_wide lin3e93_sweep lin3i14_e606_gate.
From Coq Require Import Arith Lia ZArith NArith List String.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e584_plan lin3e221_loop lin3e476_step lin3i14_e606_gate lin3e686_select lin3e690_price lin3e93_sweep.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque LevelInv altitude p4 lin3e605_dispatch.inRange startDepth lin3e694_law.driveReturn.
From L3 Require Import lin3e756_wide.
Definition band k z t u g (h:route) :=
 match h with
 | Early => False
 | _ => (match h with Outer => z=0 | _ => 0<z end) /\ z+7<=k /\
        affordable k z t u /\ (Z.of_nat g<=p4 (altitude k (S z)-3))%Z
 end.
Definition Wide n t u g r z h src :=
 LevelInv n t u g r src /\ band (level n) z t u g h.
Lemma chosen k z t u g h : band k z t u g h -> startDepth k (reserve_at t u)=z.
Proof.
 destruct h; cbn [band].
 - intros (_ & L & A & _). exact (bracket_depth k z t u ltac:(lia) A).
 - intros (_ & L & A & _). exact (bracket_depth k z t u ltac:(lia) A).
 - intros [].
Qed.
