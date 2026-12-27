From L3 Require Import e17_to_f74_low e184_to_e227_upper e229_to_e233_mark e229_to_e549_four e232_to_e493_land e235_to_e538_residue e239_to_e506_start
 e246_to_h10_exit e246_to_i25_sizes e272_to_e501_sheet e39_to_w08_pow e491_to_e706_join e499_to_e512_hit.
From L3 Require lin3e41_tow.
Import lin3e41_tow lin3e525_tick lin3e257_gate.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e540_visit.
Import lin3e223_place lin3e540_touch lin3e540_cross lin3e526_scan lin3e526_child lin3e526_stop lin3e529_join lin3e539_unwind lin3e279_rows
 lin3e299_loose lin3e540_visit lin3e20_zone lin3e521_scale lin3e233_mark lin3e366_train lin3e539_limit lin3e273_merge.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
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
Lemma act_visit ka Q a p z b e w :
 actionAt (upperP ka) (atDate ka Q) a p z b e w <-> visit ka Q a p z b e w.
Proof.
 split;intro A;destruct A.
 - exact (regularVisit _ _ _ _ _ _ H).
 - exact (shortVisit _ _ _ _ _ _ _ H H0 H1).
 - exact (contactVisit _ _ _ _ _ _ _ _ H H0).
 - exact (onward _ _ _ _ _ _ H).
 - exact (turnShort _ _ _ _ _ _ _ H H0 H1).
 - exact (turnContact _ _ _ _ _ _ _ _ H H0).
Qed.
Definition fullRow d r rs g gf :=
 scanned d r rs /\ (4100<=g)%N /\ enough d (lastPaid (dP d) r rs) g gf.
Lemma row_charged d r rs g gf :
 fullRow d r rs g gf -> charged d r rs (sixGap (dP d)) g gf.
Proof.
 intros (S0 & H & E). rewrite (proj2 (proj2 S0)) in E.
 destruct E as ((A & B & C) & L & _).
 split;[exact S0|]. split;[exact (conj eq_refl H)|]. split;[|exact L].
 split;[exact A|]. split;[exact B|]. unfold gate. rewrite C. reflexivity.
Qed.
