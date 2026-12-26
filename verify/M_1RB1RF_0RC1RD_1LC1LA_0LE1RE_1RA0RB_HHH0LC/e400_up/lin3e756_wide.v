From BusyCoq Require TM.
From Coq Require Import Arith Lia ZArith NArith List String.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e584_plan lin3e687_row lin3e221_loop lin3e476_step lin3e606_gate lin3e605_dispatch lin3e686_select lin3e687_range lin3e689_law lin3e690_price lin3e694_law lin3e638_blank lin3e643_bridge lin3e93_sweep.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque LevelInv altitude p4 inRange startDepth at_frame occupiedAt driveReturn.
Inductive route := Outer | Inner | Early.
Definition band k z t u g (h:route) :=
 match h with
 | Early => z+6<=k /\ driveSize k z t u /\ (Z.of_nat g<=p4 (dbAt k z-1))%Z
 | _ => (match h with Outer => z=0 | _ => 0<z end) /\ z+7<=k /\
        affordable k z t u /\ (Z.of_nat g<=p4 (altitude k (S z)-3))%Z
 end.
Definition Wide n t u g r z h src :=
 LevelInv n t u g r src /\ band (level n) z t u g h.
Definition contactState n t u g r z h c :=
 match h with
 | Outer => at_frame n t u r c
 | Inner => occupiedAt n t u r z c
 | Early => driveReturn n t u g r z c
 end.
Lemma chosen k z t u g h : band k z t u g h -> startDepth k (reserve_at t u)=z.
Proof.
 destruct h; cbn [band].
 - intros (_ & L & A & _). exact (bracket_depth k z t u ltac:(lia) A).
 - intros (_ & L & A & _). exact (bracket_depth k z t u ltac:(lia) A).
 - intros (L & A & _). exact (drive_selected _ _ _ _ L A).
Qed.
Lemma outer_band k t u g : 7<=k ->
 (inRange k t u g <-> band k 0 t u g Outer).
Proof.
 intro K. rewrite <-old_range,bracket. cbn [band]. intuition lia.
Qed.
Theorem open_wide n t u g r z h src :
 Wide n t u g r z h src ->
 exists c,src -[tm]->+ c /\ contactState n t u g r z h c.
Proof.
 intros [A B]. destruct h;cbn [contactState].
 - destruct B as (E & L & F). subst z.
   pose proof (proj1 (old_range _ _ _ _) (proj2 (bracket _ _ _ _ _) F)) as G.
   destruct (level_clock _ _ _ _ _ _ A G) as (c & P & H).
   exists c. exact (conj P (named_entry n t u r c (level n-7) ltac:(lia) H)).
 - destruct B as (_ & L & F). exact (occupied_depth _ _ _ _ _ _ _ A L (proj2 (bracket _ _ _ _ _) F)).
 - destruct B as (L & F & G). exact (early_return _ _ _ _ _ _ _ A L F G).
Qed.
