(* lin3ya3_vocab, by hand (stage lin3ya3): THE VOCABULARY OF THE PRODUCT TABLE, taken out of lin3xs4_reg and lin3xs4_over (texts copied): the table type ProdLevel, the kinds of a second row, the reading of stored tables (prodOf, prodOfU), and four facts on the level's residue and root date.
   To be used: lin3xs4_reg must IMPORT this file and must not define ProdLevel or secKind again (two copies would be two types).  Until that swap this file is used by nothing.  No checker, no level, no step bound. *)
From Coq Require Import Arith List ZArith Lia.
From L3 Require lin3e671_law lin3e221_loop lin3f27_link lin3w12_rowg lin3w48_c_w12_level lin3w48_c_w18_low.
From L3 Require Import lin3e221_loop lin3y03_num lin3y03_level lin3xe2_num lin3xe2_reg lin3xh0_reg.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Notation F1 := lin3f27_link.F1.
Inductive secKind := SPaid | SOdd | SEven | STight | SZero.
Record ProdLevel := Build_ProdLevel { pS:stopKind; pR:rootKind; pQ:Z; pC:Z; pTwo:Z*secKind; pRows:list (Z*rkind) }.
Definition bandK (s:stopKind) : bool := match s with Wide | Lift => true | _ => false end.
Definition m2 k := Nat.eqb (k mod 4) 2.
Definition m3 k := Nat.eqb (k mod 4) 3.
Definition plainR (r:rootKind) : bool := match r with First | FirstOdd | Extra | Void => true | _ => false end.
Definition secF (U:Z) (kd:secKind) : lin3f27_link.front := match kd with SOdd => lin3w48_c_w18_low.lowFront (slotOf U) | SEven => F1 | _ => lin3w12_rowg.frontOf (slotOf U) end.
Definition thirdK (w:rowKind) : rkind := match w with Even3 => EvenU | Odd3 => OddU | _ => Norm end.
Definition secK (r:RegLevel) : secKind := match gW r with Tight => STight | Odd2 => SOdd | Low2 => if (row 0 r mod 4=?0)%Z then SZero else SEven | _ => SPaid end.
Definition prodOf (r:RegLevel) : ProdLevel := Build_ProdLevel (gS r) (gR r) (gQ r) (gC r) (row 0 r,secK r)
 (match List.tl (gCut r) with nil => nil | U3::us => (U3,thirdK (gW r))::List.map (fun U=>(U,Norm)) us end).
Definition prodOfU (r:UniLevel) : ProdLevel := Build_ProdLevel (uS r) (uR r) (uQ r) (uC r) (fst (uTwo r),match snd (uTwo r) with TwoPaid => SPaid | TwoOdd => SOdd | TwoEven => SEven end) (uRows r).
Lemma mod_nat k C a : Z.of_nat (rootDate k)=C -> (C mod 4=?Z.of_nat a)%Z=true -> rootDate k mod 4=a.
Proof. intros V H. apply Z.eqb_eq in H. apply Nat2Z.inj. rewrite Nat2Z.inj_mod,V. exact H. Qed.
Lemma route_ok n0 : (if m2 (level (S n0)) then true else m3 (level (S n0)))=true -> level (S n0) mod 4=2 \/ level (S n0) mod 4=3.
Proof. unfold m2,m3. destruct (Nat.eqb_spec (level (S n0) mod 4) 2) as [E|_];intro H;[left;exact E|right;exact (proj1 (Nat.eqb_eq _ _) H)]. Qed.
Lemma c12 n0 : 2*(8*level (S n0)+64)<=rootDate (level (S n0)) -> 12<=rootDate (level (S n0)).
Proof. intro Big. clear - Big. lia. Qed.
